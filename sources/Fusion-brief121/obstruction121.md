# What the sharp surface estimate loses on smoothing

## 1. Two independent traces become one

Consider the supplied manuscript *A stellarator model with finite coils and an ideal energy minimum*, especially §§1.5, 4.3 and 6. Its estimate of half a derivative of each height exploits two independent tangent magnetic fields on the same surface. The construction allows a jump. The actual project requires continuous magnetic field, finite edge and bounded volume current. We test precisely the transfer of the estimate, without requiring the physical plasma to obey the ideal equations. Keep the 21 December brief, fixed47, fixed48, joint120 and all earlier conditions.

Let $S$ be any smooth surface in the interior of the gas, for example a retained pressure level. Suppose a smooth nonzero $B$ is tangent on an open patch and solenoidal in a neighbourhood. For displacements $u$ supported in the neighbourhood use the graph
$$
  G(u)=\|u\|_2^2+\|\operatorname{div}u\|_2^2+
                       \|\operatorname{curl}(u\times B)\|_2^2 .           \tag{1}
$$
Use fixed length, field and displacement units throughout, or positive dimensional weights on these terms. Sobolev norms on patches use smooth fixed coordinates with cutoffs and inhomogeneous weights.

Even for smooth divergence-free displacements supported arbitrarily close to this patch, **no bound of the squared normal trace in $H^s$ by (1) holds for any $s>-1/2$**. In particular even control of this height in $L^2$ fails. The result includes an arbitrarily thin but positive transition with arbitrarily strong magnetic shear. The constants in the proof are for a fixed smooth equilibrium. There is no assumption of proximity to a previously computed plasma.

The exact local trace norm is instead equivalent in squares to
$$
   \|f\|_{H^{-1/2}(S)}^2+\|B\cdot\nabla_S f\|_{H^{-1/2}(S)}^2 ,
                       \qquad f=u\cdot n_S.                              \tag{2}
$$
Here exact means minimizing (1) over lifts of $f$ from a smaller patch, with a cutoff in a larger patch. On physical scales this distinguishes three questions. A single material level can corrugate at low ideal energy. An average over different depths may still cost half a derivative. Any actual calculation must quantify the shortest scales represented and the response at the other scales.

## 2. Proof of the local trace equivalence

Use local coordinates $(x,y,z)$ with $B=\partial_x$ and $S=\{z=0\}$. Flow a transverse two-disc from coordinates whose $z=0$ line is the intersection with $S$. Uniqueness of field lines and tangency give the surface equation. Write the volume density as $J_0$ and the contravariant components of $u$ multiplied by $J_0$ as $v$. Then $\partial_x J_0=0$. The commutator identity
$$
             \operatorname{curl}(u\times B)=[B,u]-B\operatorname{div}u
$$
gives an equivalent graph norm
$$
            \|v\|_2^2+\|\partial_x v\|_2^2+
                           \|\operatorname{div}_{x,y,z}v\|_2^2 .
$$
The physical normal equals the third component on the surface up to a smooth nonzero multiplier, which also preserves (2) up to constants.

Extend by zero with the cutoff understood. Fourier transform in $(x,y)$ with variable $\xi$, put $a=1+\xi_1^2$, $q=\widehat v_3$, $w=(\widehat v_1,\widehat v_2)$ and use prime for $\partial_z$. The integrand is
$$
             a|q|^2+a|w|^2+|q'+i\xi\cdot w|^2 .
$$
At fixed $q$ minimize with $w=i\xi q'/(a+|\xi|^2)$. The result is $a(|q|^2+|q'|^2/(a+|\xi|^2))$. At fixed $q(0)$ its minimum integrated on both half-lines is
$$
           \frac{2a}{\sqrt{a+|\xi|^2}}|q(0)|^2 .
$$
Complete a square on each half-line, with equality at $q=q(0)\exp(-|z|\sqrt{a+|\xi|^2})$. This proves (2). For a smooth lift one may use a Gaussian in the scaled variable instead, with comparable cost. Multiplication by a fixed spatial cutoff equal to one over the smaller trace support preserves the graph bound.

If two sides admit separate lifts but share one height and the same tangent field, each side still gives only half this trace weight, up to fixed constants. In contrast, adding a second independent tangent direction in (2) does control all of $H^{1/2}$. The new trace calculation locates precisely what is lost.

## 3. A packet satisfying incompressibility and leaving the wall fixed

For smooth compactly supported nonzero $\chi(x,y)$ on the small patch and smooth $\lambda$ compactly supported with $\lambda(0)=1$, set
$$
  \psi_k=k^{-1}\chi(x,y)\lambda(kz)\sin(ky),\qquad
  v_k=(0,-\partial_z\psi_k,\partial_y\psi_k), \qquad k\to\infty .
$$
These fields are divergence free. The resulting physical $u_k$ and $\partial_x v_k$ are uniformly bounded, and the support volume is $O(1/k)$. Hence $G(u_k)=O(1/k)$, whereas the trace has squared $H^s$ norm comparable to $k^{2s}$ for fixed $s$. Indeed it is a nonzero smooth amplitude times $\cos(ky)$ plus a term with a prefactor $1/k$. Translation of its rapidly decreasing Fourier transform gives both bounds. Thus any inequality pricing squared $H^{1/2}$ height by (1) through frequency scale $k$ on these packets needs a constant growing at least as $k^2$. This is a scale statement for localized modes, without claiming finite Fourier support.

The perturbation vanishes near every physical wall, any fixed finite family of separated closed levels for sufficiently large $k$ and all windings. It has no magnetic leakage outside its support under the frozen-flux test. The wall can be at any fixed positive distance. Keeping the transform, the separation, all coil currents and any finite number of exterior field measurements fixed cannot repair this estimate. Even finitely many additional linear constraints on the perturbations can be imposed by taking more packets on disjoint subpatches than there are constraints, and choosing a null vector of coefficients of Euclidean norm one at each $k$. Localization to a subpatch with a coefficient bounded away from zero preserves the lower. This assertion does not include continuum constraints on every internal current.

This is a local obstruction to a mode-independent *estimate*. It does not predict an instability growth rate. Nor does it assert the availability of perturbations down to arbitrary wavelengths in a real device.

## 4. True ideal potential energy and finite amplitudes

Let $B,p$ now be a static smooth ideal equilibrium on the patch, $q=p+|B|^2/(2\mu_0)$ and $\nabla_B B/\mu_0=\nabla q$. Keep the material outside fixed. For a diffeomorphism $\eta=I+u$ supported there, $J=\det D\eta>0$, $D_B=B\cdot\nabla$, the change of exact adiabatic potential energy at exponent $\gamma>1$ is
$$
 \Delta V=\int \left[
   \frac{|D_Bu-(J-1)B|^2}{2\mu_0 J}
  +p\,\frac{J^{1-\gamma}-1+(\gamma-1)(J-1)}{\gamma-1}
  +\frac{B\cdot D_Bu}{\mu_0}-q(J-1)\right]dx .                         \tag{3}
$$
Expand the frozen magnetic energy $|D\eta B|^2/(2\mu_0J)$ to obtain this identity. The integral of the last two terms is
$$
 \int\big[J(q(\eta)-q-\nabla q\cdot u)+(J-1)\nabla q\cdot u\big]\,dx,     \tag{4}
$$
by integration by parts and the change of variables for $q$. No tangential or normal boundary term is present.

Take the time-$t$ flow of each fixed $u_k$ in §3, with $t$ here a deformation parameter. It preserves volume exactly and displaces $S$ normally to first order by $t f_k$. By (3)–(4),
$$
  \left|\lim_{t\to0}\frac{\Delta V}{t^2}\right|
      \le C(\|D_Bu_k\|_2^2+\|u_k\|_2^2)\le C'/k .
$$
The perturbed surface is a normal graph at sufficiently small $t$ for each $k$. The height divided by $t$ converges smoothly to $f_k$. The same contradiction therefore holds for finite energy on any neighbourhood allowing all these paths for sufficiently small amplitudes, even under fixed finite-order smallness requirements on displacements and heights. On a closed smooth torus the weighted Wiener sizes with polynomial weights used in the supplied manuscript also go to zero at fixed $k$ by taking sufficiently many derivatives. A strictly enforced Fourier cutoff would be a different test.

The mode limit is at **fixed** positive smoothing width. A coercivity claim restricted to a fixed or thickness-dependent band can coexist with this obstruction.

## 5. Testing the initial kinetic constraints

There is also a perturbation of constrained gas data for which a quadratic kinetic and field difference norm cannot restore single-level trace control. Take smooth data at one instant in a gas patch clear of material and prescribed sources. Require all phase integrals used below to be regular, with the positional densities, currents and their needed derivatives bounded. Let $\Phi_t$ be the same volume-preserving flow as in §4. In Eulerian momentum $P$ put
$$
 \begin{aligned}
    f_{s,t}(x,P)&=f_s(\Phi_t^{-1}x,P),\\
    B_t(\Phi_t x)&=D\Phi_t(x)B(x),\\
    E_t(x)&=E(x)-\epsilon_0^{-1}\int_0^t\rho_\sigma(x)u_k(x)\,d\sigma ,
 \end{aligned}
$$
where $\rho_\sigma=\rho_p\circ\Phi_\sigma^{-1}$ on the patch. The auxiliary parameter $\sigma$ does not denote plasma time. Assume no other local charge, or leave any fixed nonmobile charge unchanged. Since $\partial_\sigma\rho_\sigma=-\operatorname{div}(\rho_\sigma u_k)$, Gauss holds exactly. Magnetic divergence vanishes by flux pushforward. All electromagnetic changes have compact support and leave winding currents and circulation integrals on untouched exterior loops unchanged. At zero parameter, $\partial_t B_t=\operatorname{curl}(u_k\times B)$.

The kinetic inventory and integrals of local phase functions with no explicit position dependence are exactly unchanged. This includes integrated reference collision production and fitted local nuclear rates with the same incoming products. All species at a point move together, without changing momenta. Pressure labels and origin tags are transported with them. If the support misses the boundary of the central sample, even the integrated central thermal trace of a transported split is unchanged. None of these statements prices changed material history, incoming correlations, total electric work or kinetic derivatives. The fields prescribe changed time derivatives through Maxwell's equations. Neither a frozen magnetic evolution nor stationarity after preparation follows.

## 6. The size of the kinetic perturbation

For weight $w_s(x,P)$ suppose the local square integral in momentum of $\sqrt{w_s}\,\nabla_x f_s$ is uniformly bounded on the patch, with the continuity needed for differentiation in this norm. Then
$$
 \lim_{t\to0} t^{-2}\left[\sum_s\int w_s |f_{s,t}-f_s|^2+
       \int\left(\epsilon_0|E_t-E|^2+\frac{|B_t-B|^2}{\mu_0}\right)\right]
       \le C G(u_k).
$$
Indeed the phase derivative is $-u_k\cdot\nabla_x f_s$ and the electric derivative is $-\rho_p u_k/\epsilon_0$. For positive distributions with justified second differentiation one can also use relative particle entropy, with weight proportional to $1/f_s$.

The ceiling on net toroidal plasma current on every complete meridian persists for sufficiently small $t$ at fixed $k$ when the unperturbed data have uniform slack. Current changes uniformly by $O_k(|t|)$ on a bounded patch of uniformly bounded intersection area with the cuts. The prescribed coil-only field at preparation is unchanged. This test generally changes the local force residual and the current derivative. Gradient measurements, collisional response at later times, equipment errors and accessibility by the allowed actuation laws remain to be tested. A canonical cotangent lift would also transform momentum and charge a different derivative cost.

Neither the sharp-interface estimate nor its failure under smoothing establishes kinetic stability or its failure in the physical problem. A different way to retain a geometric estimate is to price an average instead of one trace. See stress121.
