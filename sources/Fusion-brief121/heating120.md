# A positive initial rate from the ordered collisions

## 1. Fix the plasma energy source

Use a uniform part of the 32,000 Pa plateau of [geometry93](geometry93.md) and [gas93](gas93.md). Change the ion temperature to $T_i=9$ keV and the electron temperature to $T_e=11$ keV. Use the resting Jüttner probabilities with total number $n=32000/(20j)$ per cubic metre for each sign, $j=1.602176634\,10^{-16}$ J/keV. Use equal D and T on the first launch and pure H on the second. The current and charge vanish at these distributions. The stress stays exactly $32000 I$ in pascals. Below we include a small odd correction. Thermal transfer draws on the electrons already present.

Use all ordered collisions of the reference law, the fitted forward channels and flux factors in [reaction97](reaction97.md) §2, no initial products, uniform gravity of magnitude at most $10$ m/s$^2$ acting by rest mass and no local processing. Keep the same nonuniform initial field with zero electric field here. All measurements below are instantaneous and local.

* The D–T release density is above $6060$ W/m$^3$ and its derivative above $420$ W/m$^3$/s.
* On H a smooth lower test of the cut pressure gives above $14340$ Pa and its derivative above $1030$ Pa/s. This is a trial counting the primary protons up to the test cutoff.

The [interval proof](kinetic120/heating.py) includes burn depletion. The earlier near-equilibrium inverse only estimated the change of current. Here the sign of the fuel response uses the **full** radial collision derivative. The sign alone gives no lifetime.

## 2. The contact term heats the tail through a radial flux

In this chapter a symbol $m$ for a rest energy in keV includes $c^2$ and conversion to keV. Write $m_e$ for the electron value, $t_s=T_s/m_s$, $x=|u|$ in each species' dimensionless momentum, $a=\sqrt{1+x^2}$ and $z=u/a$. Let $M_e$ be the unit Jüttner law per $d^3u$ of the electrons. Use $M,K,H$ of operator84 §§1–2, and $\kappa_i=\Gamma/[(m_i j/c^2)^2 c^3]$ in m$^3$/s.

The matrix annihilates the relative velocity, so integration by parts gives $M[M_e]z=t_e K[M_e]$. Thus the flux inside the collision divergence on an ion equals $\kappa_i n (m_i/m_e)(1-T_e/T_i)F_i K[M_e]$. Put $h(x)=H[M_e](u)$ and $\hat u=u/x$. Radial symmetry and boundedness at zero imply
$$
 \begin{aligned}
 K[M_e]\cdot\hat u&=x^{-2}\int_0^x y^2 h(y)\,dy,\\
 C_{ie}^0/F_i &=\kappa_i n(m_i/m_e)(T_e/T_i-1)
       \left(\frac{x}{a t_i}K[M_e]\cdot\hat u-h(x)\right).
 \end{aligned}                                                    \tag{1}
$$
All ion pairs at these common ion temperatures balance. In the average against a radial test gravity contributes zero and magnetic rotation does no work. For D–T the first variation of the product incidence uses the rate kernel averaged against the other fuel. This is radial at the stated launch. It is essential to test each leg, including depletion.

## 3. Uniform bounds without angle quadrature

Set $C=(2\pi t_e)^{-3/2}$, $H_0=8\pi C$, $\alpha=(1-1.25t_e)^{3/2}$ and
$$
 U=1+\frac{4+8\pi C(3/(4\pi C))^{2/3}}{H_0}.
$$
The bounds of kinetic102 §4 give $M_e\le C$ and $M_e\ge\alpha C e^{-(a-1)/t_e}$. The positive contact in $h$ is $8\pi M_e/a$. The ordinary part is bounded above by $4+4\int M_e(w)/|u-w|\,dw$ since $r\le1+\sqrt{r^2-1}$ and $r^2-1\ge |u-w|^2/(a^2b^2)$ for the Lorentz factors $a,b$. Fill the central ball at density $C$ to bound the last integral. Hence $0\le h/H_0\le U$.

For kinetic energy $K_i\le L_i$ in keV set $g_i=1+L_i/m_i$, and use
$$
 \begin{aligned}
 \nu_i&=H_0\kappa_i n(m_i/m_e)(T_e/T_i-1),\\
 d_i&=\frac{\alpha e^{-L_i/(m_i t_e)}(1+1/g_i)}{3g_i T_i},\\
 C_{ie}^0/F_i&\ge \nu_i(d_i K_i-U).                               \tag{2}
 \end{aligned}
$$
Indeed $h/H_0\ge\alpha e^{-L_i/(m_i t_e)}/g_i$ on the entire inward ray and $x^2/a=(K_i/m_i)(1+1/a)$. Above the cutoff keep $-\nu_i U$.

On H use $L_H=120$. Take a smooth nonincreasing weight $\chi$ equal to one up to 118 keV and zero at and above 120. Use $\chi\,p\cdot v/3$ in the laboratory. Integrate (2) through 118 and discard the remaining nonnegative contribution. In $c p$ coordinates measured in keV the radial volume element is $4\pi(m+K)\sqrt{K(2m+K)}\,dK$. The Jüttner normalizer lies between $(2\pi m T_i)^{3/2}$ and this number times $(1-1.25 t_i)^{-3/2}$ by exponential tangents. The script uses cells of width $1/32$ keV and includes the zero endpoint.

## 4. A two-energy integral for D–T

Use $D,T$ for the two rest energies, $E$ for invariant excess, $S=D+T+E$ and $b$ for the boost kinetic energy of the pair in keV. The centre-of-momentum magnitude $k$ and ion energies $z_i$ satisfy
$$
 k^2=\frac{(S^2-(D+T)^2)(S^2-(D-T)^2)}{4S^2},\qquad z_i^2=m_i^2+k^2.
$$
Write $Z_i$ for the normalizers of §3. After integration of the incidence angles the expected rate coefficient in m$^3$/s is the integral in $dE\,db$ of
$$
 \frac{16\pi^2 c S k^2 \sigma(E)}{Z_D Z_T}
 \sqrt{2S}\sqrt b \sqrt{1+b/(2S)}\, e^{-(E+b)/T_i}.               \tag{3}
$$
Here $\sigma$ is in m$^2$. The reaction factor before integration is $cDT\sqrt{r^2-1}\,\sigma$ divided by the product of lab particle energies. The denominators give the two invariant measures. At fixed total four-momentum the delta integral of these measures is $4\pi k/S$ as seen in the rest frame. Use $DT\sqrt{r^2-1}=Sk$. The remaining measure is $S\,dE\,d^3P/P^0$ with total momentum in energy units, and $d^3P/P^0$ integrates radially to $4\pi\sqrt{b(2S+b)}\,db$. The thermal product is constant on the angle sphere. Thus in (2) replace $K_i$ by its conditional mean
$$
                      k^2/(z_i+m_i)+b z_i/S.                      \tag{4}
$$
The release factor outside the integral is bounded below by $17589j(n/2)^2$. Use it after checking positivity.

## 5. Depletion and tails

Both D–D reactions remove D. Use the rate caps $17$ and $2.55$ in units of $10^{-22}$ m$^3$/s from reaction97 for D–T and each D–D respectively. The factor $1/2$ in event count cancels the loss of two deuterons. Discard tritium production. Hence the sum of both fractional fuel derivatives from reactions is at least $-(n/2)(34+5.10)10^{-22}$ per second. Include the electron terms by setting
$$
          D_0=U(\nu_D+\nu_T)+(n/2)(34+5.10)10^{-22}.
$$
On $0.5\le E\le200$, $0\le b\le180$ the derivative integral has the extra factor $\sum_i\nu_i d_i K_i-D_0$, using $L_i=400$ and (4). For positive terms in (3) use $1$ in place of $\sqrt{1+b/(2S)}$ and for the negative term use $1+180/(4S)$. The two elementary integrals of $\sqrt b$ and $b^{3/2}$ against the exponential use the error function. Divide $E$ into intervals of width $1/32$ keV. All differences are evaluated before taking directed lower endpoints.

Off this rectangle the fit either vanishes or $K_D+K_T\ge180$. The omitted derivative costs at most
$$
 D_0(17\,10^{-22}) e^{-.8(180)/T_i}
       \prod_{i=D,T}(.2-1.25 t_i)^{-3/2}
$$
in the rate coefficient per second. This uses the full thermal tails and the same exponential tangents. After this debit the rate coefficient exceeds $8.62\,10^{-23}$ m$^3$/s at launch and its derivative exceeds $5.98\,10^{-24}$ m$^3$/s$^2$. These are properties of the fitted comparison.

## 6. Start without an electric acceleration of the current

A zero electric field and a uniform gas do not suffice. Relativistic gravity changes the charge current at launch. Retain its terrestrial magnitude up to 10 m/s$^2$, acting by constant rest-mass force. The resulting derivative costs less than 17 A/m$^2$/s since the normalized acceleration tensors of either sign lie between zero and identity. Reactions are rotation equivariant and contribute zero vector at this base.

Use the four smooth electron dipoles of [kinetic102](kinetic102.md) §§1–6. Their interpolation preserves the moments of $z/a,z,u$, the entire even part and the magnetic term of the initial current derivative for arbitrary local field. The charge-current rate from collisions is exactly linear in the dipole by parity. The kernel enclosures there use isotropic partners, and the bound of §3 there is independent of their temperatures. The script repeats them with 11 keV electron and 9 keV fuel normalizers, 50 intervals per bump and the full temperature-dependent tails. The response in the normalization of kinetic102 (5) is above $6\,10^{13}$ A/m$^2$/s per unit amplitude and the relative cost is below 251000 times that amplitude. Thus a constant dipole below $3\,10^{-13}$ in amplitude cancels the vector even with gravity. Its relative cost is below $8\,10^{-8}$. It preserves all energy densities, though the collision responses need not stay those of thermal equilibrium.

The dipole changes only the odd part of the ion collision row at this instant. It leaves both measured scalar rates above unchanged. Its effect on the stress rate is included in the spatially uniform tensor in local120. This is a preparation, with no change to the collision law.
