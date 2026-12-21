"""UNTRUSTED float screen: the bounce action along Littlejohn guiding centres in the QA2R field.

Integrates the vacuum guiding-centre equations in cylindrical coordinates,

    dx/dtau = w b + eps (2 w^2 + B/h) / (2 B^3)  B x grad|B|,     dw/dtau = -(b . grad|B|) / (2 h),

(lengths in R0, time in R0/v, w = v_par/v, h = E/mu the mirror field, eps = m v/(q B0 R0)) from a
birth on the launch line at phase 0. At sample times the script traces the field line through the
guiding centre to both mirror points and evaluates the first-well action
J = int sqrt(2 (h - B)) dl and the section label (field line at lifted angle 0).

Reported: the oscillation of J inside a bounce (first order in eps), its change between successive
turning points of the same kind (second order), and the path of the label. Nothing here is a proof.
"""
import argparse
import json

import numpy as np
from scipy.integrate import solve_ivp

import bounce_mirror_pilot as pilot

LEVEL = 5300546391395933 / 5000000000000000


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--eps", type=float, nargs="+", default=[6.7e-6, 2e-5, 6e-5])
    parser.add_argument("--label", type=float, default=0.474)
    parser.add_argument("--height", type=float, default=LEVEL)
    parser.add_argument("--bounces", type=int, default=6)
    parser.add_argument("--samples", type=int, default=24, help="samples per bounce")
    parser.add_argument("--output")
    parser.add_argument("--radial-only", action="store_true",
                        help="at the samples record only the position between the two tori")
    parser.add_argument("--selftest", action="store_true",
                        help="evaluate the action from several points of one field line")
    args = parser.parse_args()
    ev, seeds = pilot.load_inputs()
    c, a = [pilot.seed_cut(*s, np.array([0.0]))[0][:, 0] for s in seeds]
    h = args.height

    def field(R, phi, z):
        return np.array(ev.B_cyl(np.asarray(R, float), np.asarray(phi, float),
                                 np.asarray(z, float)), float)

    d = 2e-4
    offs = np.array([-2, -1, 1, 2]) * d
    coef = np.array([1, -8, 8, -1]) / (12 * d)

    def norm_grad(R, phi, z):
        """|B|, B and the physical gradient of |B| (fourth-order differences)."""
        Rs = np.concatenate([[R], R + offs, np.full(8, R)])
        ps = np.concatenate([[phi], np.full(4, phi), phi + offs, np.full(4, phi)])
        zs = np.concatenate([[z], np.full(8, z), z + offs])
        B = field(Rs, ps, zs)
        nb = np.linalg.norm(B, axis=0)
        grad = np.array([coef @ nb[1:5], coef @ nb[5:9] / R, coef @ nb[9:13]])
        return nb[0], B[:, 0], grad

    def line(phi, y):
        B = field(y[0], phi, y[1])
        return np.array([y[0] * B[0] / B[1], y[0] * B[2] / B[1]])

    def hit(phi, y):
        return float(np.linalg.norm(field(y[0], phi, y[1]))) - h
    hit.terminal = True
    hit.direction = 1

    def well(R, phi, z):
        """Action, mirror angles and section label of the field line through a point."""
        legs, ends = [], []
        here = hit(phi, [R, z])
        for s in (-1, 1):
            leg = solve_ivp(line, (phi, phi + s * 12), [R, z], method="DOP853",
                            rtol=1e-12, atol=1e-14, events=hit, dense_output=True)
            legs.append(leg)
            # at a mirror point the field rises at once on one side: the well ends there
            probe = leg.sol(phi + s * 1e-4)
            if here > -1e-9 and hit(phi + s * 1e-4, probe) > here:
                ends.append(phi)
            else:
                found = [e for e in leg.t_events[0] if abs(e - phi) > 1e-6]
                ends.append(found[0] if found else np.nan)
        left, right = ends

        def state(p):
            p = np.asarray(p)
            out = np.where(p < phi, legs[0].sol(np.minimum(p, phi)), legs[1].sol(np.maximum(p, phi)))
            return out
        mid, half = (left + right) / 2, (right - left) / 2
        n = 3000
        theta = (np.arange(n) + 0.5) * np.pi / n - np.pi / 2
        ps = mid + half * np.sin(theta)
        y = state(ps)
        B = field(y[0], ps, y[1])
        nb = np.linalg.norm(B, axis=0)
        arc = nb * y[0] / B[1]
        weight = half * np.cos(theta) * np.pi / n * arc
        action = float(np.sum(weight * np.sqrt(2 * np.maximum(h - nb, 0.0))))
        label = state(np.array([0.0]))[:, 0] if left <= 0.0 <= right else np.array([np.nan] * 2)
        return action, left, right, label

    grid = np.linspace(0, 2 * np.pi, 1441)

    def radial(R, phi, z):
        """Position between torus C (0) and torus A (1) in the half-plane of angle phi."""
        cuts = [pilot.seed_cut(seed, grid, np.array([phi]))[0][:, :, 0] if False else
                np.array([pilot.seed_cut(seed, th, np.array([phi]))[0][:, 0] for th in grid]).T
                for seed, _ in seeds]
        centre = cuts[0][:, :-1].mean(axis=1)
        radii = []
        ang = np.arctan2(z - centre[1], R - centre[0])
        for cut in cuts:
            th = np.unwrap(np.arctan2(cut[1] - centre[1], cut[0] - centre[0]))
            rad = np.hypot(cut[0] - centre[0], cut[1] - centre[1])
            if th[-1] < th[0]:
                th, rad = th[::-1], rad[::-1]
            radii.append(np.interp(ang, th, rad, period=2 * np.pi))
        here = np.hypot(R - centre[0], z - centre[1])
        return float((here - radii[0]) / (radii[1] - radii[0]))

    start = c + args.label * (a - c)
    b0 = float(np.linalg.norm(field(start[0], 0.0, start[1])))
    axis = (a - c) / np.dot(a - c, a - c)
    if args.selftest:
        print(json.dumps(dict(radial_of_start=radial(start[0], 0.0, start[1]),
                              radial_of_C=radial(c[0], 0.0, c[1]), radial_of_A=radial(a[0], 0.0, a[1]))))
        base = well(start[0], 0.0, start[1])
        ref = solve_ivp(line, (0, base[2]), start, method="DOP853", rtol=1e-13, atol=1e-15,
                        dense_output=True)
        for p in (0.0, 1.0, 3.0, 4.9, base[2] - 1e-3, base[2] - 1e-8, base[2]):
            y = ref.sol(p)
            J = well(y[0], p, y[1])
            print(json.dumps(dict(phi=p, J_minus_base=J[0] - base[0], left=J[1], right=J[2],
                                  label_error=float(np.linalg.norm(J[3] - start)))))
        return
    runs = []
    for eps in args.eps:
        def rhs(t, s):
            R, phi, z, w = s
            nb, B, grad = norm_grad(R, phi, z)
            v = w * B / nb + eps * (2 * w * w + nb / h) / (2 * nb ** 3) * np.cross(B, grad)
            return [v[0], v[1] / R, v[2], -np.dot(B, grad) / (2 * h * nb)]

        def turn(t, s):
            return s[3]
        base = well(start[0], 0.0, start[1])
        period = 2 * 130.2  # approximate, only for the sampling grid
        horizon = args.bounces * period
        times = np.linspace(0, horizon, args.bounces * args.samples + 1)
        sol = solve_ivp(rhs, (0, horizon), [start[0], 0.0, start[1], np.sqrt(1 - b0 / h)],
                        method="DOP853", rtol=1e-12, atol=1e-14, t_eval=times, events=turn,
                        dense_output=True)
        rows = []
        for t, s in zip(sol.t, sol.y.T):
            row = dict(t=float(t), phi=float(s[1]), w=float(s[3]),
                       radial=radial(s[0], s[1], s[2]),
                       energy_defect=float(s[3] ** 2 + norm_grad(s[0], s[1], s[2])[0] / h - 1))
            if args.radial_only:
                row.update(J=np.nan, u=np.nan, label=[np.nan, np.nan])
            else:
                J, left, right, label = well(s[0], s[1], s[2])
                row.update(J=J, u=float(np.dot(label - c, axis)), label=list(map(float, label)))
            rows.append(row)
        turns = []
        for t, s in zip(sol.t_events[0], sol.y_events[0]):
            J, left, right, label = well(s[0], s[1], s[2])
            turns.append(dict(t=float(t), phi=float(s[1]), J=J, u=float(np.dot(label - c, axis)),
                              radial=radial(s[0], s[1], s[2]), position=[float(s[0]), float(s[2])],
                              well=[float(left), float(right)], label=list(map(float, label))))
        Js = np.array([r["J"] for r in rows])
        upper = [r for r in turns if r["phi"] > 0]
        lower = [r for r in turns if r["phi"] < 0]
        summary = dict(
            eps=eps, J0=base[0], bounces=args.bounces,
            oscillation_per_eps=float((np.nanmax(Js) - np.nanmin(Js)) / eps)
            if not args.radial_only else None,
            radial_range=[float(min(r["radial"] for r in rows)), float(max(r["radial"] for r in rows))],
            turning_radial=[r["radial"] for r in turns],
            energy_defect=float(max(abs(r["energy_defect"]) for r in rows)),
            turning_J_minus_J0=[r["J"] - base[0] for r in turns],
            upper_step_per_eps2=[float((y["J"] - x["J"]) / eps ** 2) for x, y in zip(upper, upper[1:])],
            lower_step_per_eps2=[float((y["J"] - x["J"]) / eps ** 2) for x, y in zip(lower, lower[1:])],
            u_range=[float(np.nanmin([r["u"] for r in rows])), float(np.nanmax([r["u"] for r in rows]))],
            label_end=rows[-1]["label"], label_start=rows[0]["label"])
        print(json.dumps(summary), flush=True)
        runs.append(dict(summary=summary, samples=rows, turns=turns))
    if args.output:
        with open(args.output, "w") as out:
            json.dump(dict(height=h, label=args.label, field_at_birth=b0, runs=runs), out, indent=1)


if __name__ == "__main__":
    main()
