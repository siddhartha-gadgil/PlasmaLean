# How far does the current calculation survive evolution?

## 1. Start the finite-edge gas with both fields

Take (4)–(6) with $w=\lambda^\beta$, $\beta$ small as in stress101. Use the all-space comparison of boundary92 §1 and wall92 §13 with the invariant kernels of reaction97, stationary principal windings, gravity on all mobile particles, output legs, smooth bounded processing and initially empty stocks. Choose a fixed neighborhood of the new pressure band strictly separated from the processing layers, other currents and material. We use neither zero plasma perturbation nor zero incoming face values in the existence estimate. At launch impose the comparison electric field zero, static winding current, stationary initial conductors with zero induced current and both Maxwell constraints. In a control comparison use a prescribed past record, with strictly delayed responses. Restrict the following interval to before the first changed command, or include the actual smooth control response and derivative in the expansion.

The original edge has the first spatial and first two weak momentum bounds of gas93 §3 required by wall92. In the modified part those bounds are uniform. In fact $\lambda/w$ stays small and the pressure current and even corrections have fixed momentum tails. Cutoff derivatives in the outer collar are bounded by separation. The compact harmonic changes used to select the plateau are fixed before varying $\lambda$. Charge neutrality and magnetic divergence are exact. Thus the argument of wall92 §13 gives a time $\tau>0$ independent of sufficiently small $\lambda$, with a nonnegative weak solution on $[0,\tau]$ and
$$
      \|(f,E,B,\text{stocks})(t)-(f,E,B,\text{stocks})(0)\|
                                  \le C t .                        \tag{12}
$$
Here the norms are the weighted sup estimates on weak time representatives of boundary90 §6 and wall92 §13, on the numerical units used there. Constants absorb conversion to SI seconds. More explicitly, convolve the data with common positive unit mollifiers preserving the two divergence constraints. The regularized current mismatch tends to zero. All other stationary trial residuals are bounded by the weighted derivative bounds just given, the kernel estimates and the fixed field bound. Apply the scalar comparison of boundary90 on a common short time interval, then its compactness argument at fixed $\lambda$. Only the estimates through these orders need to be uniform across the family. The compact winding and the field of the original gas are both in the reference.

## 2. Turn a derivative into a test of actual weak motion

For a fixed smooth spatial test $\psi$ compactly supported in the interior region use $q_s v_s\cdot\psi$ in each charged weak equation. Weight the momenta by an expanding cutoff before removing it. The right side after integration by parts differs from its launch value by $O_\psi(t)$ under (12). For the transport and force terms this follows directly from bilinearity and the value and tail bounds. For the Coulomb terms integrate both score derivatives off the two distribution factors. Only the kernel and its **first** derivatives occur against the first and second derivatives of the velocity test. On compact momentum sets their singularities have orders at most one and two in relative momentum per mass, respectively. At large momenta one can use the bounds below. No derivative of the actual gas is used in this estimate. The event terms have the bounded incident caps and bounded velocity tests on all legs. The result is
$$
 \int\psi\cdot(j_p(t)-j_p(0))\,dx
        =t\int\psi\cdot\dot j_p(0)\,dx+O_\psi(t^2).
$$
The dot on the right denotes evaluation of the weak equation at launch as in (10). Since $E(0)=0$, Faraday's law gives $B(t)-B(0)=O(t^2)$ against any fixed smooth spatial test. Subtracting the initial Ampère identity and integrating now gives
$$
 \epsilon_0\int\psi\cdot E(t)\,dx
     =-\tfrac12 t^2\int\psi\cdot\dot j_p(0)\,dx+O_\psi(t^3).           \tag{13}
$$
The tests can be chosen independently of $\lambda$. On the resulting time window $0<t\le c_1\lambda$ a positive multiple of $\lambda t^2$ persists in the signed gravity-subtracted measurement of collision101 §4, for some $c_1>0$. Choose the sign of $X$ to make $\int X\cdot\nabla p>0$, take $\lambda$ small to absorb the initial errors, and take $c_1$ small enough for the remainder in (13). This is an interior field response in a weak evolution, with a time window shrinking with the added current. It gives no experimental observation threshold.

## 3. Tail check for the current test

Write $u,w$ for the two momenta per rest mass and light speed, $L=\max(\sqrt{1+|u|^2},\sqrt{1+|w|^2})$, $d=|u-w|$. Constants include dimensional factors. For $d<1$ the line segment bound on the gradient of the energy gives $d^2/(2L^2)\le r-1\le d^2/2$. Use
$$
  h I-(u-w)\otimes(u-w)+(r-1)(u\otimes w+w\otimes u)
$$
for the matrix numerator inside the brackets of the Coulomb kernel. Its size is $O(L^2d^2)$ and its derivative $O(L^2d)$, since $|\partial r|\le C L d$ and here in fact $|\partial r|\le C d$ by comparability of the two energies and the Lipschitz velocities with local derivative $O(1/L)$. This gives bounds $C L^5/d$ and $C L^7/d^2$ on kernel and first derivatives. For $d\ge1$ use $r\le2L^2$, $h\ge d^2/L^2$, $\partial r=O(L)$. When $r\le2$ the numerator is $O(L^2)$, and its derivative $O(L^3)$, giving at worst $C L^8$ after differentiating the prefactor. For $r\ge2$ use $h\asymp r^2$, the numerator bound $O(r^2+rL^2)$ and the differentiated bound $O(rL+L^3)$. These powers are integrable against the two order-twenty weights in (12). There is no contact term from a first derivative of the locally inverse-distance kernel. Using its second derivatives as ordinary functions would be invalid.

## 4. Transfer the test to a perturbed run

On the same support the exact twice-integrated Maxwell identity is
$$
 \epsilon_0 E(t)=\epsilon_0 E(0)+\epsilon_0t\dot E(0+)
    -\int_0^t(t-s)(\mu_0^{-1}\operatorname{curl}\operatorname{curl}E
                         +M E+L+\partial_s j_o)\,ds .               \tag{14}
$$
This uses (11), now with $L$ the current-rate remainder there. Include jump contributions in the distributional integral. Keep the direct coefficient on the actual distribution, not just its leading value. For any changed history subtract (14) between histories before testing. Include the initial change of field and current, differences of every integrated term and boundary contributions if the support moves. Here a fixed interior test suffices. A sufficiently large change of the counter-current, plasma response or launching data can remove the sign in (13). No member of the required disturbance set is discarded for that reason. The positive short time in (12) gives neither uniqueness in a physical class nor continuation through the required durations.
