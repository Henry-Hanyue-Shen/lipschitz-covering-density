//! Panel (a). Samples in one variable whose balls cover the interval [0, 1] end to end.

pub const M: f64 = 2.0;
pub const EPS: f64 = 0.03;

/// The function drawn in panel (a). Its slope is below `M` on [0, 1].
pub fn f(x: f64) -> f64 {
    let t = x - 0.36;
    0.12 + 1.15 * t * t + 0.035 * (1.0 - (9.0 * t).cos())
}

/// Radius (f(s) - beta + eps) / M of the ball of a sample at `s`.
pub fn radius(s: f64, beta: f64) -> f64 {
    (f(s) - beta + EPS) / M
}

/// Places the samples from left to right so that consecutive balls touch.
fn cover(beta: f64) -> Vec<f64> {
    let (mut left, mut samples) = (0.0, Vec::new());
    while left < 1.0 {
        if 1.0 - radius(1.0, beta) < left {
            samples.push(1.0);
            break;
        }
        // The left end s - radius(s) increases with s, because the slope of f is below M.
        let (mut lo, mut hi) = (left, 1.0);
        for _ in 0..60 {
            let mid = 0.5 * (lo + hi);
            if mid - radius(mid, beta) < left {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        samples.push(lo);
        left = lo + radius(lo, beta);
    }
    samples
}

fn least(samples: &[f64]) -> f64 {
    samples.iter().map(|&s| f(s)).fold(f64::INFINITY, f64::min)
}

/// Samples and their least value `beta`, where the balls are drawn with this `beta`.
pub fn design() -> (Vec<f64>, f64) {
    let mut beta = (0..=200_000).map(|i| f(i as f64 / 200_000.0)).fold(f64::INFINITY, f64::min);
    for _ in 0..200 {
        let next = least(&cover(beta));
        if (next - beta).abs() < 1e-14 {
            break;
        }
        beta = next;
    }
    let samples = cover(beta);
    let beta = least(&samples);
    (samples, beta)
}

/// Corners of the lower envelope H(x) = max_s f(s) - M |x - s| on [0, 1].
pub fn envelope(samples: &[f64]) -> Vec<(f64, f64)> {
    let mut corners = vec![(0.0, f(samples[0]) - M * samples[0])];
    for (i, &s) in samples.iter().enumerate() {
        corners.push((s, f(s)));
        if let Some(&t) = samples.get(i + 1) {
            let x = 0.5 * (s + t) + (f(s) - f(t)) / (2.0 * M);
            corners.push((x, f(s) - M * (x - s)));
        }
    }
    let last = samples[samples.len() - 1];
    if last < 1.0 {
        corners.push((1.0, f(last) - M * (1.0 - last)));
    }
    corners
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn samples_guarantee_eps() {
        let (samples, beta) = design();
        let lowest = envelope(&samples).iter().map(|c| c.1).fold(f64::INFINITY, f64::min);
        assert!(beta - lowest <= EPS + 1e-12);
    }
}
