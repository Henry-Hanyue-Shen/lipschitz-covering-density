//! Panel (b). Samples in two variables whose l1 balls cover the square [-1, 1]^2.

pub const M: f64 = 4.0;
pub const EPS: f64 = 0.4;
/// Level lines of f that are drawn.
pub const LEVELS: [f64; 6] = [0.012, 0.05, 0.12, 0.24, 0.42, 0.7];

/// The function of panel (b), with minimum 0 at the two points x^2 = 0.27, y = x / 4.
pub fn f(x: f64, y: f64) -> f64 {
    let (u, v) = (x * x - 0.27, y - 0.25 * x);
    1.1 * u * u + 0.55 * v * v
}

/// A ball of the dyadic subdivision and the sample that belongs to it.
pub struct Ball {
    pub center: (f64, f64),
    pub radius: f64,
    pub sample: (f64, f64),
}

/// Splits the l1 ball of radius 2 around 0 into quarters until M r <= f(s) - beta + eps
/// at the projection s of the center onto the square.
fn subdivide(beta: f64) -> Vec<Ball> {
    let (mut kept, mut stack) = (Vec::new(), vec![((0.0, 0.0), 2.0)]);
    while let Some(((x, y), r)) = stack.pop() {
        let s: (f64, f64) = (f64::clamp(x, -1.0, 1.0), f64::clamp(y, -1.0, 1.0));
        if (x - s.0).abs() + (y - s.1).abs() >= r {
            continue;
        }
        if M * r <= f(s.0, s.1) - beta + EPS {
            kept.push(Ball { center: (x, y), radius: r, sample: s });
        } else {
            let h = 0.5 * r;
            stack.extend([((x + h, y), h), ((x - h, y), h), ((x, y + h), h), ((x, y - h), h)]);
        }
    }
    kept
}

/// Balls whose radii are admissible for the least sampled value.
pub fn design() -> Vec<Ball> {
    let mut beta = 0.0;
    loop {
        let balls = subdivide(beta);
        let least = balls.iter().map(|b| f(b.sample.0, b.sample.1)).fold(f64::INFINITY, f64::min);
        if least <= beta + 1e-15 {
            return balls;
        }
        beta = least;
    }
}

/// The closed curves {f = level}, solved for y on each interval of x.
pub fn level_lines(level: f64) -> Vec<Vec<(f64, f64)>> {
    let r = (level / 1.1).sqrt();
    let outer = (0.27 + r).sqrt();
    let intervals = if r < 0.27 {
        let inner = (0.27 - r).sqrt();
        vec![(-outer, -inner), (inner, outer)]
    } else {
        vec![(-outer, outer)]
    };
    let n = 120;
    intervals
        .into_iter()
        .map(|(a, b)| {
            (0..2 * n)
                .map(|i| {
                    let t = std::f64::consts::PI * i as f64 / n as f64;
                    let x = 0.5 * (a + b) - 0.5 * (b - a) * t.cos();
                    let u = x * x - 0.27;
                    let h = ((level - 1.1 * u * u).max(0.0) / 0.55).sqrt();
                    (x, 0.25 * x + if i <= n { h } else { -h })
                })
                .collect()
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn balls_are_admissible_and_cover() {
        let balls = design();
        let beta = balls.iter().map(|b| f(b.sample.0, b.sample.1)).fold(f64::INFINITY, f64::min);
        assert!(balls.iter().all(|b| M * b.radius <= f(b.sample.0, b.sample.1) - beta + EPS + 1e-12));
        for i in 0..=200 {
            for j in 0..=200 {
                let (x, y) = (-1.0 + 0.01 * i as f64, -1.0 + 0.01 * j as f64);
                assert!(balls
                    .iter()
                    .any(|b| (x - b.sample.0).abs() + (y - b.sample.1).abs() <= b.radius + 1e-12));
            }
        }
    }
}
