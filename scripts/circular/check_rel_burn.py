"""Rational enclosures for the accepted relativistic D-T source in N-472.

Run python3 scripts/circular/check_rel_burn.py from the repository root.
All decisions use exact fractions. All decimal displays round outwards.
The panel test encloses the stated model, without experimental uncertainties.
"""
from fractions import Fraction as Q

from check_burn import ceil, floor, negative_exp, sample, sqrt_hi, sqrt_lo


def rest_energies():
    """Return rest energies in keV using the nominal nuclear masses."""
    mass = ("3343.5837768", "5007.3567512", "6644.6573450",
            "1674.92750056", ".91093837139")
    return tuple(Q(x) * 299792458**2 / Q("1.602176634e14") for x in mass)


def kinematics():
    d, t, alpha, neutron, electron = rest_energies()
    total = d + t
    release = total - alpha - neutron
    assert Q("17589.24788799") < release < Q("17589.247888")
    assert 510 < electron < 511 and d > 1875000 and d < t
    assert total > 4684000 and alpha > d
    # Check the SI reduced mass interval used by check_burn.sample.
    reduced = d * t / total * Q("1.602176634e-16") / 299792458**2
    assert Q("2.001e-27") < reduced < Q("2.005e-27")
    # Incident invariant energy and the flux relative to the Gaussian variable.
    delta = Q(".000214")
    assert 400/d < delta
    assert sqrt_lo(1-delta)/(1+delta) > Q(".9995")
    assert sqrt_hi(1+delta) < Q("1.0005")
    assert (1-delta)/(1+200/total) > Q(".9997")
    assert Q("81.1")/Q(".9997") < 82
    assert 400*200/(2*d) < Q(".022") and Q(".0003")*82 < Q(".025")
    assert sqrt_hi(400*(2*total+800)) < 62000
    # The center energy increases and its fraction decreases with w.
    def daughter(w):
        return (w*w + alpha*alpha - neutron*neutron) / (2*w)

    assert alpha > neutron
    assert Q("3560.85") < daughter(total)-alpha < Q("3560.86")
    for w in (total, total+82):
        assert Q(".7964") < daughter(w)/w < Q(".7965")
        assert daughter(w)**2-alpha**2 < 164000**2
    assert 3*164000*62000/total**2 < Q(".0015")
    assert 164000*sqrt_hi(2*total+564)/total < 108
    assert 3560+Q(".7964")*400-108*20 > 1700
    assert 3578+Q(".7965")*400+108*20 < 6100
    assert 3560*(2*alpha+6500)/(2*alpha+13000) > 3556
    assert (Q(".01")+Q(".0005")*82+Q(".204")*Q(".025")
            + Q(".0006")*400+Q(".797")*Q(".025")) < Q(".4")
    return release


def panels(step=32):
    """Enclose the gate and cross section on panels in the Gaussian energy E₀."""
    t0, t1 = Q(15), Q("15.01")
    m1, m2 = Q("1.128"), Q("1.13")
    assert m1**2*Q(22, 7) < 4 < m2**2*Q("3.14")
    tail = 199/t1
    assert m2*(tail+1)*negative_exp(tail)[1]/sqrt_lo(tail) < Q("1e-5")
    assert Q(15, 4)*t1**2/(1-Q("1e-5")) - Q("22.5")**2 < 340
    peak = lo = hi = second = incident = signed = Q(0)
    for i in range(8*step, 82*step):
        a, b = Q(i, step), Q(i+1, step)
        left = Q(".9997")*a
        if b < Q("8.9") or left > Q("81.1"):
            continue
        low, high = sample(left, b)
        low *= Q(".9995")
        high *= Q("1.0005")
        peak = max(peak, high)
        wl = m1*sqrt_lo(a/t1)*negative_exp(b/t0)[0]/(t1*step)
        wu = m2*sqrt_hi(b/t0)*negative_exp(a/t1)[1]/(t0*step)
        lower = wl*low if 9 <= left and b <= 81 else Q(0)
        lo += floor(lower, 10**10)
        hi += ceil(wu*high, 10**10)
        second += ceil(wu*high**2, 10**10)
        incident += ceil(wu*high*(b+Q(3, 2)*t1), 10**10)
        # Negative panels require the lower weight even for an upper bound.
        y = b-Q("48.5")
        signed += ceil((wu*high if y >= 0 else lower)*y, 10**10)
    assert peak < Q("16.9") and Q("2.550009") < lo and hi < Q("2.606081")
    assert second < Q("25.51") and incident < Q("180.675") and signed < Q("-3.97")
    eps = Q(".00001")
    mean, upper = Q("2.549"), Q("2.607")
    assert lo-2*eps*peak > mean and hi/(1-eps)**2 < upper
    assert incident/(1-eps)**2 < 181
    assert upper/(mean*(1-eps)**2) < Q("1.024")
    d, t = rest_energies()[:2]
    a = t/(d+t)
    assert Q(".599") < a < Q(".601")
    assert a**2+(1-a)**2 < Q(".522") and a**4+(1-a)**4 < Q(".16")
    sum_sq = (2*upper**2 + Q(".16")*(Q("25.51")-upper**2)
              + Q(".362")*(26*upper)**2/Q("337.5"))/(1-eps)**3
    assert sum_sq/(200*mean) < Q(".043")
    return peak, lo, hi, second, incident, signed


def depletion():
    """Check the ten-second burn, deposition reserve and remaining fuel."""
    assert Q("1.024")*(Q(".204")*Q("48.5")+Q(".797")*Q("22.515")+Q(".025")) + Q("60.86") < 90
    variance = Q("1.024")*(Q(".204")**2*42**2 + Q(".797")**2*Q("1.5")*Q("15.01")**2)
    assert sqrt_hi(variance)+Q(".4") < sqrt_lo(Q(350))
    x = Q(".43")
    z, zhi = negative_exp(x)
    assert z > Q(".65") and (1-z)/x < Q(".813") and (1/z-1-x)/x**2 < Q(".581")
    assert 90*Q(".813")+Q(".581")*350/164 < 115*Q(".65") and Q(".581")*172 < 115
    assert 3560*(1-negative_exp(Q(15))[1]**2)/30 > 118
    low = Q(".009")*Q("2.549")/4
    assert low*z > Q(".0037") and 3*low*z > Q(".011")
    gain = 17589*low*(1-zhi)/Q(".043")/50
    assert gain > Q("16.398")
    high = Q(".00652")
    assert Q("2.607")/400 < high and 3590*high/3 < Q("7.81")
    assert 3590*high < Q("23.43")
    assert negative_exp(Q(".845"))[0] > Q(".42")
    lost = 20*high
    assert Q("22.5") - sqrt_hi(340*lost*(1-Q(".42")-lost))/(1-lost) > Q("17.1")
    assert Q("17.1")/(1+Q(200, 1875000))**2 > 17
    assert 15/(1-lost) < Q("17.25")
    assert Q("8.9")/(1+Q(200, 1875000)) > Q("7.99")
    return gain


def controller():
    """Check both electron profiles and the velocity-based thermal inventory."""
    for cutoff, goal in ((24, 13), (55, 31)):
        assert Q(3, 5)*cutoff*(1+Q(cutoff, 1022))/(1+Q(cutoff, 510)) > goal
    assert Q(31**2, 2*566) > Q(24**2, 2*510)
    assert (31*(1+Q(55, 1075))-13)/18 < Q("1.09")
    assert Q("22.5")/(1+Q(200, 1875000)) > Q("22.49")
    assert Q("22.5")+Q("25.51")*(1+Q(55, 1075)) < 50
    assert Q("25.5")-Q("7.81")-Q("14.51")*Q(".0652") > Q("16.74")
    assert Q("25.51")+Q(181, 40) == Q("30.035") < Q("30.1")
    assert Q("30.1")*(1+Q(55, 1075)) < Q("31.65")
    assert Q("5.35e-37")*10**20/Q("1.602176634e-16")*Q("1.131")*sqrt_hi(Q(22)) < Q("1.8")
    assert Q(".9")*((3556-400)*Q(".0037")-Q(".09")*Q("23.43")
                    - Q("22.5")*Q(".00652")-Q("1.8")) > 1
    low, high = Q(13*24, 510+24), Q(31*55, 510+55)
    slope = (high-low)/18
    assert 0 < slope < 1

    def deficit(u):
        return low+slope*(u-13)

    te = Q(2, 3)*(Q("16.74")-deficit(Q("16.74")))
    w = Q("7.81")
    inventory = 48-w-deficit(Q("30.035")-w)-Q(48*200, 1875000)
    assert te > Q("10.43") and inventory > Q("38.35")
    return te, inventory


def main():
    if not __debug__:
        raise RuntimeError("This interval checker requires assertions. Run without -O.")
    release = kinematics()
    values = panels()
    gain = depletion()
    temp, energy = controller()
    for label, x, lower in [
        ("Mass release, keV", release, True),
        ("Pointwise upper", values[0], False),
        ("Mean lower", values[1], True),
        ("Mean upper", values[2], False),
        ("Second upper", values[3], False),
        ("Incident upper", values[4], False),
        ("Signed upper", values[5], False),
        ("Homogeneous gain lower", gain, True),
        ("Electron temperature lower, keV", temp, True),
        ("Thermal inventory lower, keV per electron", energy, True),
    ]:
        n = (floor if lower else ceil)(x, 10**10)*10**10
        whole, frac = divmod(abs(int(n)), 10**10)
        print(label, ("-" if n < 0 else "") + f"{whole}.{frac:010d}")
    print("All N-472 rational inequalities passed")


if __name__ == "__main__":
    main()
