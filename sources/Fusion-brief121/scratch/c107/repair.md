# Correcting a comparison multiplier in construction106

## 1. The affected row

Use construction106 (C1)–(C3) and continuation106 with this correction. The last line of (C2) bounds a strong collision on the original first leg when its partner changes. It used a bound relative to $M_i$. At contact the comparison actually divides by $L_i M_i$, with $L_i=(d_i^2+|z|^2)^{1/2}$ and $z=u/\gamma$. That distinction matters for slow particles. The original justification omitted this division in the second summand. The old program evaluates its stated formula and does not certify this step. Preserve the earlier files as a record.

For a cold first particle, keeping the split and ordered masses of construction106 §5, put
$$
 \mathcal C_{ij}
 =D_2\left(t_i^{-2}+(d_i t_i)^{-1}\right)
     +D_1/t_i+D_0/d_i.
$$
Replace the last line of (C2) by
$$
 +\sum_j\left[C^L_{ij}(\delta_i s+a_i)u_j+
                   M_0\mathcal C_{ij} w_j\right].
$$
Apply the replacement to every partner, including the broad births in $w_j$. The same velocity Jacobian and physical collision coefficients are used. No conditions on the shapes, motion or occupancies have been added.

Indeed
$$
 \nabla M_i=-M_i z/t_i,\qquad
 D^2M_i=M_i\left[z\otimes z/t_i^2-
                   (I-z\otimes z)/(\gamma t_i)\right].
$$
Use $|z|^2/L_i\le |z|\le1$, $|z|/L_i\le1$, $1/L_i\le 1/d_i$ separately. This proves the displayed coefficient for the Hessian, drift and zeroth order terms, including the diagonal contact. The absolute partner bound $w_j$ and the doubled temperature estimate of construction106 §6 are unchanged. The first summand in the last row already bounds a speed multiplier relative to $L_iM_i$. The broad comparison uses $H_i$ alone and the weak cone pairings have no such denominator. No change is needed to those coefficients.

Using $C_{ij}(t_i)/d_i$ throughout the second summand is also sufficient algebraically but the resulting numerical test failed the old bound on local current. Retaining the two speed factors before estimating the Hessian and gradient gives the required improvement.

## 2. Every loading and the smaller-time history

The independent copy kinetic107/repair.py repeats kinetic106/create.py with both coefficients on the changed partner replaced as above. The dynamic variables, times and all acceptance assertions stay unchanged. It uses 160-bit Arb enclosures, all 256 intervals of the loading cover in construction106 §11, the same positive matrix exponential and outward tail. I ran the new check and kinetic106/motion.py. The following are upper bounds rounded out from the new intervals.

| Quantity over $.01\le\lambda\le1$ | Upper |
|---|---:|
| Scaled matrix norm | 54.496 |
| $a_e$ | .008228 |
| $a_D$ | .063151 |
| $a_T$ | .063009 |
| $F$ in V/m | 94392 |
| $\delta_D,\delta_T$ | .141226 |
| $b$ | $3.710\,10^{-8}$ |
| Unsigned meridian current in A | 75844 |
| Local current in $\mathrm{A/m^2}$ | 64954 |

The tail after degree 120 is still bounded by $10^{-15}$ per scaled component, by the last-term check and subsequent ratio at most $54.496/121<1/2$. The enclosure retains $M_0+\delta_i+a_i\sqrt{1+d_i^2}+2b<U$ on the fuel rows. Hence the count upper $n_c U/2$ includes the new tritons even though their pointwise high-energy tail uses a different envelope.

Consequently the reference estimates of continuation106 §§1–7 and motion106 §§1–4 retain their printed thresholds throughout $2.30\lambda^{-.44}$ ps. The fitted gain margin still exceeds $4.89\lambda^2$ MW. At $\lambda=.01$ the rotation check still uses $F<95000$ V/m, yielding over 6.88 radians with failure probability below .0025 among the stated launch selection. At $\lambda=1$ the original 2.30 ps comparison can be used in the overlap argument of energy107. These facts concern the same reference and preparation as in construction106, with all of its limitations. The separate H proof in work106 uses a different comparison and has no dependence on (C2).

Run with the following commands from the project root.

~~~sh
python -B kinetic107/repair.py
python -B kinetic106/motion.py
~~~
