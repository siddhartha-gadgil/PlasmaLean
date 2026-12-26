"""Thermal reference bounds for two energy-conserving, independently relaxing D–T fuels."""

from fractions import Fraction as Q

from collisional_thermal_burn import exp_minus_lower, exp_minus_upper, floor_at, response_lower, response_upper
from narrow_burn_clock import ceil_at, sqrt_floor


REST_MIN = Q(1800000)  # keV; lower bound for either fuel rest energy


def partition_ratio(theta):
    """Upper bound for Z_J/Z_G at the same temperature; the lower bound is one."""
    a = theta / REST_MIN
    return 1 + Q(15, 8) * a + Q(15, 16) * a**2


def mean_kinetic_upper(theta):
    a = theta / REST_MIN
    return theta * (Q(3, 2) + Q(5, 4) * a * Q(15, 4) + a**2 * Q(105, 32))


def square_kinetic_upper(theta):
    a = theta / REST_MIN
    return theta**2 * (Q(15, 4) + Q(5, 4) * a * Q(105, 8) + a**2 * Q(945, 64))


def verify():
    initial = Q(15)
    hi = Q(16)
    assert mean_kinetic_upper(initial) / Q(".96") < Q("1.5") * hi
    assert mean_kinetic_upper(hi) / hi < Q("1.50005")
    assert partition_ratio(hi) < Q("1.00002")
    assert square_kinetic_upper(hi) < 961
    assert partition_ratio(hi)**2 * (hi / 10)**3 < Q("2.03")**2
    pressure_error = Q("2.03") * 961 / (2 * REST_MIN)
    assert (Q("22.5") - 200 * Q(".04") - pressure_error) / Q(".96") > Q("15.103")
    tail_start = Q(199) / hi
    assert Q("1.13") * (tail_start + 1) * exp_minus_upper(tail_start) / sqrt_floor(tail_start, 10**6) < Q(1, 50000)
    panels = [(Q(j, 8), Q(j + 1, 8)) for j in range(80, 640)]
    responses = [response_lower(left, right) for left, right in panels]
    stages = [
        (Q("13.7"), 10, Q("1.8254"), Q("1.23")),
        (Q("12.5"), 10, Q("1.5535"), Q("1.73")),
        (Q("11.3"), 7, Q("1.1298"), Q("2.80")),
        (Q("10.0"), 4, Q(".7051"), Q("5.11")),
    ]
    elapsed = Q(0)
    for step, (lowest, cap, claimed, seconds) in enumerate(stages, start=1):
        b = Q(step, 100)
        min_energy = (Q("22.5") - 200 * b) / (1 - b)
        assert min_energy > Q("1.50005") * lowest
        total = Q(0)
        for (left, right), response in zip(panels, responses):
            # At fixed E, theta^(-3/2) exp(-E/theta) has no interior minimum.
            density = min(
                Q("1.128") * sqrt_floor(left / theta, 10**6) * exp_minus_lower(right / theta) / theta
                for theta in (lowest, hi)
            )
            total += floor_at((right - left) * density * min(cap, response), 10**9)
        lower = (total - cap * Q(2, 50000)) / Q("1.00002")**2
        assert lower > claimed
        actual_floor = claimed - cap * (2 * b - b**2)
        assert Q(".005") * actual_floor * seconds > Q(".01")
        elapsed += seconds
        print("burn", b, "thermal response >=", floor_at(lower, 10**6),
              "rate after losses >=", actual_floor, "time increment <", seconds)
    assert elapsed == Q("10.87") < 11
    # On the accepted lab support and theta >= 10, J/G <= exp((E0-K)/theta).
    err = Q(200**2, 2 * 1800000 * 10)
    assert 1 / (1 - err) < Q("1.002")
    total_upper = Q(0)
    kernel_peak = Q(0)
    for j in range(56, 736):
        left, right = Q(j, 8), Q(j + 1, 8)
        # Separate sqrt(E) from theta^(-3/2) exp(-E/theta). The maximum of
        # the latter at E=left bounds every density on the energy panel.
        middle = min(hi, max(Q(10), 2 * left / 3))
        density = Q("1.13") * (sqrt_floor(right / middle, 10**6) + Q(".000001")) * exp_minus_upper(left / middle) / middle
        panel_response = response_upper(left, right)
        kernel_peak = max(kernel_peak, panel_response)
        total_upper += ceil_at((right - left) * density * panel_response, 10**9)
    total_upper *= Q("1.002")**2
    assert total_upper < Q("3.21")
    minimum_time = Q(".04") / (Q(".005") * Q("3.21"))
    assert minimum_time > Q("2.49")
    # Entire credit with 99% protected fuel and all eligible edge events.
    credit = 200 * 18 * Q(".01") * (1 + Q(".04") * 180 / (2 * minimum_time))
    assert credit < Q("88.1")
    print("total response <=", ceil_at(total_upper, 10**6), "intact credit upper (keV) =", credit)
    assert kernel_peak < 18
    print("microscopic kernel ceiling (1e-22 m³/s) <=", ceil_at(kernel_peak, 10**6))


if __name__ == "__main__":
    verify()
