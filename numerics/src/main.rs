//! Writes Fig. 1 of the paper as TikZ code. The figure is an illustration and is not used in any proof.
//!
//! Usage: `cargo run --release [output file]`, by default `output/figure1.tex`.

mod line;
mod plane;

use std::fmt::Write;

/// Height of both panels and width of panel (a), in millimeters.
const HEIGHT: f64 = 31.0;
const WIDTH: f64 = 45.0;
/// Range of values shown in panel (a).
const LOW: f64 = -0.075;
const HIGH: f64 = 0.68;

fn path(points: &[(f64, f64)]) -> String {
    let parts: Vec<String> = points.iter().map(|p| format!("({:.3},{:.3})", p.0, p.1)).collect();
    parts.join("--")
}

fn panel_a(out: &mut String) {
    let (samples, beta) = line::design();
    let at = |x: f64, y: f64| (WIDTH * x, HEIGHT * (y - LOW) / (HIGH - LOW));
    let map = |p: &[(f64, f64)]| -> String { path(&p.iter().map(|q| at(q.0, q.1)).collect::<Vec<_>>()) };
    let graph: Vec<_> = (0..=150).map(|i| i as f64 / 150.0).map(|x| (x, line::f(x))).collect();
    writeln!(out, "% (a) {} samples, M = {}, eps = {}", samples.len(), line::M, line::EPS).unwrap();
    writeln!(out, "\\draw[densely dashed,line width=0.4pt] {};", map(&[(0.0, beta - line::EPS), (1.0, beta - line::EPS)])).unwrap();
    writeln!(out, "\\draw[black!55,line width=0.5pt] {};", map(&line::envelope(&samples))).unwrap();
    writeln!(out, "\\draw[line width=0.8pt] {};", map(&graph)).unwrap();
    for (i, &s) in samples.iter().enumerate() {
        let r = line::radius(s, beta);
        let (a, b) = (at((s - r).max(0.0), -0.058), at((s + r).min(1.0), -0.030));
        let shade = if i % 2 == 0 { 32 } else { 10 };
        writeln!(out, "\\filldraw[fill=black!{shade},line width=0.25pt] ({:.3},{:.3}) rectangle ({:.3},{:.3});", a.0, a.1, b.0, b.1).unwrap();
    }
    for &s in &samples {
        let p = at(s, line::f(s));
        writeln!(out, "\\fill ({:.3},{:.3}) circle[radius=0.42];", p.0, p.1).unwrap();
    }
    let (p, q, e) = (at(0.045, line::f(0.045)), at(0.80, 0.148), at(1.0, beta - line::EPS));
    writeln!(out, "\\node[above right,inner sep=1pt] at ({:.3},{:.3}) {{$f$}};", p.0, p.1).unwrap();
    writeln!(out, "\\node[black!65] at ({:.3},{:.3}) {{$H$}};", q.0, q.1).unwrap();
    writeln!(out, "\\node[right,inner sep=1.5pt] at ({:.3},{:.3}) {{$\\beta-\\varepsilon$}};", e.0, e.1).unwrap();
    writeln!(out, "\\draw[line width=0.4pt] (0,0) rectangle ({WIDTH},{HEIGHT});").unwrap();
    for (x, label) in [(0.0, "0"), (0.5, "0.5"), (1.0, "1")] {
        let x = WIDTH * x;
        writeln!(out, "\\draw[line width=0.4pt] ({x},0)--({x},-0.8) node[below,inner sep=1.5pt] {{${label}$}};").unwrap();
    }
    writeln!(out, "\\node[below,inner sep=1.5pt] at ({},-3.4) {{$x$}};", 0.5 * WIDTH).unwrap();
    writeln!(out, "\\node[above right,inner sep=1.5pt] at (0,{HEIGHT}) {{(a)}};").unwrap();
}

fn panel_b(out: &mut String) {
    let balls = plane::design();
    let scale = 0.5 * HEIGHT;
    writeln!(out, "% (b) {} samples, M = {}, eps = {}", balls.len(), plane::M, plane::EPS).unwrap();
    writeln!(out, "\\begin{{scope}}[shift={{(55.6,{scale})}},x={scale}mm,y={scale}mm,xshift={scale}mm]").unwrap();
    writeln!(out, "\\begin{{scope}}\\clip (-1,-1) rectangle (1,1);").unwrap();
    for level in plane::LEVELS {
        for curve in plane::level_lines(level) {
            writeln!(out, "\\draw[black!45,line width=0.5pt] {}--cycle;", path(&curve)).unwrap();
        }
    }
    for b in &balls {
        let ((x, y), r) = (b.center, b.radius);
        let corners = [(x + r, y), (x, y + r), (x - r, y), (x, y - r)];
        writeln!(out, "\\draw[line width=0.25pt] {}--cycle;", path(&corners)).unwrap();
    }
    writeln!(out, "\\end{{scope}}").unwrap();
    for b in &balls {
        writeln!(out, "\\fill ({:.3},{:.3}) circle[radius=0.24mm];", b.sample.0, b.sample.1).unwrap();
    }
    writeln!(out, "\\draw[line width=0.4pt] (-1,-1) rectangle (1,1);").unwrap();
    writeln!(out, "\\node[above right,inner sep=1.5pt] at (-1,1) {{(b)}};").unwrap();
    writeln!(out, "\\end{{scope}}").unwrap();
}

fn main() -> std::io::Result<()> {
    let file = std::env::args().nth(1).unwrap_or_else(|| "output/figure1.tex".into());
    let mut out = String::from("% Written by numerics/src/main.rs. Do not edit by hand.\n\\begin{tikzpicture}[x=1mm,y=1mm,font=\\footnotesize,line join=round]\n");
    panel_a(&mut out);
    panel_b(&mut out);
    out.push_str("\\end{tikzpicture}\n");
    std::fs::write(&file, out)?;
    println!("{} samples in one variable, {} in two variables, written to {file}", line::design().0.len(), plane::design().len());
    Ok(())
}
