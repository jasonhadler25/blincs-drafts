"""Recompute the fixed scenarios in the private security-targets notes.

Run: python3 -I -B security_cost.py   (standard library; no inputs or network)
Aggregate dimensional arithmetic only. No cryptographic operations, simulation,
throughput measurements or predictions. See target-sources.json for provenance.
"""
from math import asin, ceil, expm1, isclose, log, log2, pi, sin
from fractions import Fraction

space = 2**128                    # one ideal uniform, uniquely identifiable result
work = space // 2                 # 50% cap, distinct tests; not early-stop mean
years = 100                       # Julian years
seconds = years * 36525 * 86400 // 100
budget = 10**12                   # hypothetical total dollars, no discounting
price = 45                        # USD/MWh, Cambridge 2025, Fig 44a
joules_mwh = 3_600_000_000
world = 31_772.35 * 10**6 * joules_mwh  # 2025 TWh, Ember via OWID
mining = 28.2 / 10**12            # J/mining hash, Cambridge Fig 26a
block = 128 / (923 * 10**9)       # J/128 bits, Shan et al. title (not a search)
kTln2 = 1.380649e-23 * 300 * log(2)  # J per unbiased bit erased, ideal limit
energy = budget * joules_mwh / price
cap = energy / work
rate = work / seconds


def show(label, x):
    print(f'{label:<53} {x:.10g}')


print('CLASSICAL | fixed levels of success, one ideal target')
print('space =', space, '  50% cap =', work)
show('100 Julian years, seconds', seconds)
show('50% cap, complete tests/s', rate)
show('50% cap in last 10 years only, complete tests/s', 10 * rate)
show('independent random preimage analogue, median tests', space * log(2))
for p in (Fraction(1, 2), Fraction(1, 100), Fraction(1, 10**6)):
    q = ceil(p * space)
    assert Fraction(q-1, space) < p <= Fraction(q, space)
    print('success', p, ': tests =', q)
    show('  complete tests/s', q / seconds)
    show('  energy ceiling at $1T and $45/MWh, J/test', energy / q)
    show('  $ at 1 pJ/test (electricity only)', q * 1e-12 / joules_mwh * price)
    show('  $ at 1 fJ/test (electricity only)', q * 1e-15 / joules_mwh * price)

print('\nUNITS | $45/MWh, 50% cap throughout')
show('2025 world electricity, J', world)
show('all that electricity 100 times, J/test', world * years / work)
show('mining reference, J/hash', mining)
show('AES accelerator reference, J/128 bits', block)
show('one ideal irreversible bit erasure at 300 K, J', kTln2)
show('energy-only allowance in units of that erasure', cap / kTln2)
for label, e in [('Shan block scale', block), ('Cambridge hash scale', mining),
                 ('1 pJ', 1e-12), ('1 fJ', 1e-15), ('1 aJ', 1e-18),
                 ('0.1 aJ', 1e-19), ('budget ceiling', cap)]:
    total = work * e
    bill = total / joules_mwh * price
    power = total / seconds
    assert isclose(bill, power * (seconds / 3600) * (price / 1e6))
    print(label + ' per test (hypothetical)')
    show('  total J', total)
    show('  mean W', power)
    show('  multiple of 2025 world generation each year', total / (years * world))
    show('  electricity USD', bill)
    show('  success fraction if $1T electricity only', min(1, energy / (e * space)))
    show('  energy per test divided by budget ceiling', e / cap)

print('\nSENSITIVITY | hypothetical amounts, constant dollars')
for money, dollars_mwh in [(1e9, 45), (1e12, 45), (1e12, 1), (1e14, 45)]:
    show(f'${money:.0e} electricity at ${dollars_mwh}/MWh, J/test',
         money * joules_mwh / dollars_mwh / work)
show('half of $1T on electricity, J/test', cap / 2)
show('other half, USD per 10^12 tests/s per 5-year lot',
     budget / 2 / (years / 5) / (rate / 1e12))
show('all-in USD per 10^12 tests', budget * 1e12 / work)
u_keys = 10**15
show('reusable-test extreme (U=10^15), 50% tests', work / u_keys)
show('reusable-test extreme at 1 pJ/test, electricity USD',
     (work / u_keys) * 1e-12 / joules_mwh * price)
show('log2(10^15) multi-target ceiling in bits', log2(u_keys))

# Counterfactual facility cost scales, not a price estimate for future chips.
# Cambridge Fig. 60(a) notes: mining capex range in USD/MW. No financing.
print('\nFAVORABLE CASE | 0.1 aJ/test for 100 years, five-year replacements')
load_mw = rate * 1e-19 / 1e6
for capital in (240_000, 1_200_000):
    purchases = load_mw * capital * (years / 5)
    show(f'  equipment at ${capital:,}/MW, USD', purchases)
    show('  USD including direct energy only', purchases + load_mw * seconds / 3600 * price)
show('CBECI modeled mining efficiency ratio 2024/2022', 41.8 / 25.3)
show('CBECI implied two-year doubling period, years', 2 / log2(41.8 / 25.3))

# Constant power, continuous improvement in *whole test* efficiency.
# 1 pJ is a round counterfactual starting cost, not a measured value.
start = 1e-12
print('\nTIME | fixed power, whole tests/J doubling every d years')
show('target gain vs 1 pJ/test', start / cap)
show('doublings if best efficiency available throughout', log2(start / cap))
for d in (5, 4, 3.9, 3.8):
    x = years * log(2) / d
    gain = expm1(x) / x            # mean efficiency relative to initial
    endpoint = start / 2**(years / d)
    prob = min(1, gain * energy / (space * start))
    print(f'd = {d:g} years')
    show('  mean gain', gain)
    show('  success fraction at 100 pJ/test initially', min(1, gain * energy / (space * 1e-10)))
    show('  final J/test', endpoint)
    show('  final J/test in units of one 300 K erasure', endpoint / kTln2)
    show('  success fraction if $1T electricity only', prob)
    show('  electricity USD to reach 50% at this mean', work * start / gain / joules_mwh * price)
    if d == 4:
        late = -expm1(-x / 10) / (x / 10) * 2**(years / d)
        show('  mean gain in final decade alone', late)
        show('  final decade only, USD for 50%', work * start / late / joules_mwh * price)
        show('  final decade only, W for 50%', rate * 10 * start / late)

# Unique marked item. Leading-order counts only, not integral circuit sizing.
print('\nQUANTUM | abstract query scale, then one illustrative logical circuit')
iterations = pi / 8 * 2**64      # Zalka eq (6) at p = 1/2, leading term
assert isclose(sin((2 * iterations + 1) * asin(2**-64))**2, .5)
depth, width = 2096, 5633         # Jaques et al. Table 8; oracle only
layers = iterations * depth
show('50% serial coherent iterations', iterations)
show('mean serial iterations/s', iterations / seconds)
show('serial logical oracle layers/s', layers / seconds)
for ns in (1, 0.01):
    # Ideal sqrt(S) parallel speedup; price ceiling in this scenario only.
    slow = layers * ns * 1e-9 / seconds
    copies = max(1, slow**2)
    print(f'{ns:g} ns per logical layer (hypothetical)')
    show('  serial duration / century', slow)
    show('  idealized parallel width factor', copies)
    show('  aggregate logical qubit-years', copies * width * years)
    show('  all-in USD ceiling per logical qubit-year', budget / (copies * width * years))

print('\nWIDTH | query-scale exponents, not implementation strength')
for t in (128, 192):
    show(f'b=192, t={t}: distinguishing exponent', 192 - t / 2)
for t in (144, 160):
    show(f'{t} vs 128, classical ideal work ratio', 2**(t-128))
    show(f'{t} vs 128, ideal serial quantum query ratio', 2**((t-128)/2))
assert seconds == 3_155_760_000 and energy == 8e19 and isclose(cap * rate, energy / seconds)
