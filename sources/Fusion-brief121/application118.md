# Two gases tested on a larger clear bore

## 1. A common design change

Use the finite comparison of construction116 §§1–8 and phase117 §§1–7, including the [auxiliary approximation](scratch/c117/viscosity.md) and [local stress](defect117.md). The gas still moves on all space. Change the winding and the separation to processing, leaving the initial taper at .79 to .80 m on both branches. In particular these are different histories from the two comparisons of reserve117. The tests apply also to any other launch and field meeting the same ledger and probe bounds below.

* Use the nominal 5400 active principal turns of [geometry91](geometry91.md) §§1–2 with [axis91](axis91.md), as in gain116 §1. This is a 5 m torus. Use its actual nominal sample, centred within .000022 m of the $R=5.42$ m circle, with sectional radius below .069 m. It lies inside $r=.490$ m. It is **not** the sample of geometry104.
* Move all stationary processing, marks and Ohmic response outside $r<1.48$ m, using the rates and conditions of transit115 and replacing 6 by 6.5 m in support bounds. Retain all mark populations, both charged and neutron, all interactions and all fields in the positive-scale construction. Their initial stocks vanish. No additional command, power or particles are supplied after preparation. Gravity is bounded by 10 m/s$^2$.
* Take the 10 keV screened H–D data of [thermal116](thermal116.md) §§1–2 and separately the 40 keV D–T data of [transit115](transit115.md) §§2–3. Density and temperature bands, screening, angular bias and pointwise charge compatibility remain as there. Use the CM laws, D–D neutron extension to 5000 keV, reciprocal events, fast products and every ordered reference collision. There is no proof that this is the physical reaction or collision list.

In particular none of the following arguments sets the turbulence, self-generated current, distribution of the charged stress or edge velocity to its initial value. They require no scalar equilibrium and impose no boundary condition at .80 m. The density may move and the pressure may become anisotropic.

## 2. Complete kinetic and mass ledger

The [directed calculation](kinetic118/virial.py) uses the following outward bounds.

| gas | launch $W$ above, J | rest mass below, kg | $W_b$ in J | $g_0$ in W | horizon in s |
|---|---:|---:|---:|---:|---:|
| H–D | 4070000 | .00000150 | 4353000 | 55 | 120 |
| D–T | 64000000 | .0000146 | 5180000000 | 3900 | 20 |

At launch use the integrated Jüttner identity $\int p\cdot v\,f=3n\Theta$ with local temperature in joules, and $p\cdot v\le2K$. The electron odd part does not enter. With $b,\ell,n,T_0$ in transit115 put
$$
 V=10\pi^2(b^2+\sqrt\pi b\ell+\ell^2),\qquad
 V_-=V-10\pi^2\ell^2(1+b/s)e^{-(s/\ell)^2},\qquad s=.79-b .
$$
The tail integral follows by bounding $r/(r-b)$ by $1+b/s$ above .79. Multiply $V_-$ by $.9897(.99)(3/2)n T_0 j$ and by two or four respectively. Use [action116](action116.md) §4 and [reserve117](reserve117.md) §2 for the upper bounds. They use no later confinement, depend only on the initial data, charge graph and energy ledger, and are unchanged by the larger winding and changed mark support. In particular the rest mass bounds are $960000 n j V/c^2$ and $4.81\,10^6 n j V/c^2$ before rounding. Gravity costs at most $10\sqrt{2m W_b}$ W since $m_i|v|^2\le2K$.

On H the initial difference field is below 4 J. The cumulative net rest release is between zero and $7210j N_D(0)<103$ J. On D–T use the upper $17590 j N_D(0)$. These follow by the **net** proton-producing count $J$ and the fuel ledger in (C2) of construction116. On D–T $J\ge0$ follows from proton count. On H $J$ dominates the D–T count by triton count. For H the initial kinetic plus field upper is 4346000 J and the preliminary $10^7$ J bound gives $g_0<55$ W before sharpening $W_b$. On D–T $19000 n j V$ suffices for $W_b$. The stationary field is translated out of this global account and retained in the local one. Use $B_0=107$ J on H in (4). For the initial impulse use $|I(0)|<.002$ J s from $x_*$ times
$$
  10^{-9}(\sqrt{2m W_b}+W_b/c)+4/c+C_*\sqrt{8\epsilon_0}
$$
on H, and zero on D–T.


## 3. A virtual deformation for the actual principal turns

Set $a=.80$ m and $d=1.276$ m. Use the weighting
$$
 [G]_r=\frac1{4\pi^2}\int (R/5)G\,d\theta\,d\phi,\qquad R=5+r\cos\theta .
$$
The following estimates give $K_C<15.1$ GJ and $C_*<34$ T m$^{3/2}$ in virial118. No derivative of the nonaxisymmetric winding field is needed in the integral.

The virtual flux deformation in leverage117 §2 works also for the nonsymmetric matrix $D=DX=\chi\,{\rm Id}+x\otimes l$, $l=\nabla\chi$. It is a test identity, with no frozen flux condition on the gas. In a smooth compact displacement use the flux pushforward by $x\mapsto x+sX$. Its derivative along the path is a curl of a compactly supported field and integrates to zero against $C$. Equating the second-order coefficients of the change in squared norm and the norm squared of the change gives
$$
 \int |Y|^2=\int |DC|^2-2(\operatorname{tr}D)C\cdot DC+
        \tfrac12 |C|^2\left[(\operatorname{tr}D)^2+\operatorname{tr}(D^2)\right] .
$$
Use convergence in square for the Lipschitz limit. With $t=x\cdot l$, the integrand on the right equals
$$
 (\chi+t)^2|C|^2-(4\chi+2t)(x\cdot C)(l\cdot C)+|x|^2(l\cdot C)^2 .
$$
An upper is $(\chi+|x||l|)^2|C|^2$. The linear term in $l$ uses reflection perpendicular to $C$ and the quadratic term is $|l\times(x\times C)|^2$.

Split $C=f_0 e_\phi/R+C_1$ with $|f_0|=\mu_0(11600)5400/(2\pi)$ T m. By the winding linkage (continuation115 §9) the azimuthal mean of $C_{1,\phi}$ vanishes on each circle. The mixed terms integrate to zero since $x,l$ have no azimuthal component in the rotating frame. Both fields are harmonic in the probe. As in the force supplement of cycle 116, subharmonicity gives
$$
 [|C_1|^2]_r\le(5-r)[|C_1|^2]_d/(5-d).
$$
Indeed the mean derivative term from the field is nonnegative by the divergence theorem. The weight derivative is bounded below by $-1/(5-r)$ times the weight.

## 4. Winding quadrature and the radial price

Use [winding.py](kinetic118/winding.py) with the option **--coils** to repeat the Q2 quadrature of [stress116](stress116.md) §§7–10, changing the first squared integrand to the **full** field. The 544 turn nodes, 288 meridian angles and 136 shifted azimuths per tenth turn, half reduced by symmetry before the fifth harmonic correction, are unchanged. The Euclidean error in the field covers the full vector. The strip bound on the squared vector uses the same Hermitian length without needing the meridional projection. The mean-square quadrature allowance .025 T$^2$ and .0002 T turn allowance are applied before a root mean square upper of 2.577 T. Restoring the fifth harmonic and permeability costs below .00025 T. Hence
$$
 [|C_1|^2]_d\le (2.578)^2-f_0^2/(5\sqrt{25-d^2}).
$$

For $s=\sqrt{25-r^2}$ let $j_0=1/s$, $j_1=-r j_0/(5+s)$ and $j_2=5 j_0/(5+s)$. These are the uniform meridian means of $1,\cos\theta,\cos^2\theta$ divided by $R$ inside the mean, using the half-angle substitution and division by $5+r\cos\theta$. The toroidal contribution to the weighted mean of the integrand is
$$
 \frac{f_0^2}{5}\left[(\chi+r\chi')^2j_0+
 10\chi'(\chi+r\chi')j_1+25(\chi')^2j_2\right].
$$
Add the residual bound from §3 with $|x|\le5+r$. Integrate with $20\pi^2 r\,dr$ and divide by $2\mu_0$. For $C_*^2$ use $f_0^2 j_0/5+[|C_1|^2]_r$ without this division. In each radial piece use 2048 cells with exact radial weights and enclose all factors over each closed cell from its own side. The decomposition removes the large artificial costs of applying the largest singular value to the full toroidal component.


## 5. What a qualifying inventory would have to contain

Use (3)–(6) of virial118 with $k=11.84$ s$^{-1}$. Use a single fixed inventory on the H–D history containing all the launch gas and the entire fixed central sample. Allow any later motions, fields and reactions in §1. If the inventory satisfies the necessary R stock inequality in (4) throughout the interval from launch to $\tau$, it must contain charged kinetic energy **outside** the original .80 m tube in at least the amounts below. These are ordinary time means.

| $\tau$ in microseconds | $\alpha$ | extra allowance on $B_0$, J | tested upper on $\bar O$, J | contradiction gap above, J |
|---:|---:|---:|---:|---:|
| 6 | 11800 | 0 | 2600 | 177000 |
| 15 | 11000 | 0 | 15000 | 109000 |
| 15 | 11000 | 115 | 0 | 40000 |

Subtract the upper for $2(\bar I-I(0))/\tau$ in (6) from the lower in (5). Every gap is positive, so every tested upper fails. The last row allows 115 J **more** than 107 J in (4), keeping all other bounds. More generally it allows a 115 J shortfall on each prefix in the lower on $W$, provided it is also subtracted in (5). This costs a further 115 J of the last gap and still leaves over 40000 J.

Thus even with arbitrary post-launch redistribution, a confined inventory entirely inside .80 m cannot pass this R stock test on the comparison. For the actual whole-space mobile inventory, the first two rows **require transport** if R holds. They do not exclude R. The argument restricts what the actual charged distributions must do. Energy in a defect, a neutron, a field, a stationary mark or a wall cannot provide $\bar O$. Energy carried back and forth by particles counts for the time they spend outside, without treating a first crossing as permanent loss.

This differs from the earlier exterior **charge** requirement. A small number of hot particles could supply the energy required here. The previous calculation used a different winding, sample and processing radius. Do not intersect their numerical thresholds.

## 6. A condition on both branches over the entire horizon

Use (7) on **every** interval at least 1 ms long within the 20 or 120 s comparison. Outcomes are independent of the tested R inequality and require no assumption on means of spatial displacement or accumulated reactions.

| gas | mean $F+N$ above | if mean $F$ at most | then mean $N$ above |
|---|---:|---:|---:|
| H–D | 260 J | 100 J | 54000 J |
| D–T | 53000 J | 20000 J | 810000 J |

For the first column use $\bar F\le\overline{F+N}$ in the square root. For the last use both proposed ceilings. Thus a gas keeping all but 810 kJ of its mean account in actual charged kinetic energy inside the tube and difference energy, on the D–T comparison, needs over 20 kJ of mean difference-field energy. By defect117 §5 that much signed cumulative electrical debit is then necessary in the mean, since the initial difference energy vanishes. A gas losing more energy to neutrons or exterior transport may evade that requirement. No fitted reaction rate is inferred from the sum $F+N$.

The estimate is also a design test before choosing the coil or the gas. With $\bar F\le f_*$ and $\bar N\le n_*$, let
$$
 B=W(0)-g_0T-10x_*m-2I_*/\Delta-(1+M)(f_*+n_*).
$$
For $B>0$ a whole candidate class with $4K_C f_*<B^2$ fails. This includes $f_*=0$. All bounds and the reference must be common to each history tested. The inequality does not license installing a coil simply because its virtual deformation is expensive.

## 7. The terms that can reverse the test

The entire physical problem permits additional incoming energy, apparatus forces and other stress. A bounded assay inside an all-space comparison is not the required physical vessel. To impose a vessel, include the momentum returned by it, particle, neutral and photon transmission, incoming and outgoing energy, moving interfaces, stored charge, circuits, induced currents and support. A wall or force in the probe changes (1).

For example, if extra force and energy distributions on the right of (1) have pairings $f_X(t)$ with $X$ and $u_\Phi(t)$ with $\Phi$, subtract from the gap in §5
$$
       -\langle f_X\rangle_\tau-\frac{2}{\tau c^2}\overline{u_\Phi}.
$$
The sign follows from (5) acquiring $+\langle f_X\rangle_\tau$ and (6) acquiring $-\overline{u_\Phi}/c^2$. For (7) lower the requirement by $-\bar f_X$. These formulas require all ledger and tensor hypotheses on the remaining terms. New sources change the bounds on $A,U$ as well. Retain any impulses at their actual times and any new endpoint mass and field terms. In particular a force directed against expansion can meet the missing pressure moment. The reference currents must remain outside the support or be included explicitly. The proof has no permission to change the chamber, invent a normal reaction at its surface, disregard P or select an unmeasured stress.

