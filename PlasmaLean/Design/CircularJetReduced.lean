/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJetSolver
public import PlasmaLean.Design.CircularAngularMean

/-! # A single reduced correction with bounds at every frequency scale -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

namespace CircleEquation


variable {K M τ s r μ b t d a A B₀ P₀ : ℝ} {B P D C w z ξ : ℝ → ℝ} {n : ℕ}

def meanCost (K M τ : ℝ) := (16*(K*M)^2/|τ|)*(1+M*K)

def normalCost (K M R : ℝ) := K+R*(K*M)+R

def angleCost (n : ℕ) (K M R : ℝ) := K*(1+2^(n+3)*M*normalCost K M R)

theorem normal_jet (hw : InverseBound K τ s r μ B₀ B w)
    (hz : InverseBound K τ s r μ P₀ P z)
    (hB : Jet (n+3) 0 d A B) (hP : Jet (n+3) 0 d M P)
    (hd : 1 ≤ d) (hK : 1 ≤ K) {R : ℝ} (bb : |b| ≤ R*A) (bt : |t| ≤ R*A) :
    Jet n 0 d (normalCost K M R*A*d^3) (fun x => w x - b*z x + t) := by
  have hM := hP.nonneg
  have dp : 0 < d := by linarith
  have kp : 0 < K := by linarith
  apply (((hw.jet hB).sub ((hz.jet hP).scale b)).add (Jet.const t hd)).weaken hd le_rfl
  calc
    _ ≤ K*A*d^3+R*A*(K*M*d^3)+R*A*d^3 := by
      apply add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right bb (by positivity)))
      exact bt.trans (le_mul_of_one_le_right ((abs_nonneg _).trans bt) (one_le_pow₀ hd))
    _ = _ := by unfold normalCost; ring

theorem angle_jet {η : ℝ → ℝ} {R : ℝ}
    (hi : InverseBound K τ s r 1 0 (fun x => D x+C x*η x) ξ)
    (hD : Jet (n+3) 0 d A D) (hC : Jet (n+3) 0 d M C)
    (hη : Jet (n+3) 0 d (normalCost K M R*A*d^3) η)
    (hd : 1 ≤ d) (hK : 1 ≤ K) :
    Jet n 0 d (angleCost n K M R*A*d^6) ξ := by
  have dp : 0 < d := by linarith
  have kp : 0 < K := by linarith
  apply (hi.jet (hD.add (hC.mul hη hd))).weaken hd le_rfl
  calc
    _ ≤ K*(A*d^3+2^(n+3)*M*(normalCost K M R*A*d^3))*d^3 := by
      gcongr
      exact le_mul_of_one_le_right hD.nonneg (one_le_pow₀ hd)
    _ = _ := by unfold angleCost; ring

/-- Only the low norms enter the mean equations. The multiplier may equal one. -/
theorem reduced_means (ht : τ ≠ 0) (hs : s ≠ 0) (hm : 1/4 ≤ μ)
    (hd : |(1-μ)/s^2| ≤ M) (hM : 1 ≤ M) (hK : 1 ≤ K)
    (hw : InverseBound K τ s r μ B₀ B w) (hz : InverseBound K τ s r μ P₀ P z)
    (hB : Jet 6 0 1 a B) (hP : Jet 6 0 1 M P)
    (hD : Jet 3 0 1 a D) (hC : Jet 3 0 1 M C)
    (hp : ∀ x, |P x-1| ≤ 1/16) (hc : ∀ x, |C x-τ| ≤ |τ|/4) :
    ∃ b t : ℝ, P₀*b+(1-μ)/s^2*t=B₀ ∧
      |b| ≤ meanCost K M τ*a ∧ |t| ≤ meanCost K M τ*a ∧
      ∀ m : ℝ, FourierData τ (fun x => D x+C x*(w x-b*z x+t)) m → m = 0 := by
  have jw : Jet 3 0 1 (K*a) w := hw.low hB
  have jz : Jet 3 0 1 (K*M) z := hz.low hP
  have jc := hC.mul jw le_rfl
  have jd := hD.add jc
  have jf := hC.mul jz le_rfl
  obtain ⟨C₀,fc⟩ := smooth_fourier τ hC.smooth hC.period
  obtain ⟨D₀,fd⟩ := smooth_fourier τ jd.smooth jd.period
  obtain ⟨Z₀,fz⟩ := smooth_fourier τ jf.smooth jf.period
  have ha := hB.nonneg
  have mp := hP.nonneg
  have kp : 0 < K := by linarith
  have mk : M ≤ K*M := le_mul_of_one_le_left mp hK
  have db : |D₀| ≤ (1+M*K)*a := by
    apply fd.abs_mean
    intro x
    refine (abs_add_le ..).trans ?_
    rw [abs_mul]
    exact (add_le_add (hD.size x) (mul_le_mul (hC.size x) (jw.size x)
      (abs_nonneg _) mp)).trans_eq (by ring)
  have bb : |B₀| ≤ (1+M*K)*a := (hw.data.abs_mean hB.size).trans
    (le_mul_of_one_le_left ha (by linarith [mul_nonneg mp kp.le]))
  obtain ⟨b,t,me,ma,ub,ut⟩ := bounded_means ht hs hm (hd.trans mk) (hM.trans mk)
    (by positivity) bb db hz.data fc fz hz.centered hp hc (fun x => (hC.size x).trans mk) jz.size
  refine ⟨b,t,me,ub.trans_eq ?_,ut.trans_eq ?_,fun _ => angular_mean fd fz fc ma⟩ <;>
    unfold meanCost <;> ring

/-- The same functions satisfy the small low norm and every higher norm
for which the coefficients have bounds. -/
structure ReducedBounds (K M τ s r μ a : ℝ) (B P D C ξ η : ℝ → ℝ) (b : ℝ) : Prop where
  step : ReducedStep s (shift τ s r) μ B P D C ξ η b
  offset : |b| ≤ meanCost K M τ*a
  normal : Jet 3 0 1 (normalCost K M (meanCost K M τ)*a) η
  angle : Jet 0 0 1 (angleCost 0 K M (meanCost K M τ)*a) ξ
  high : ∀ (n : ℕ) (d A : ℝ), 1 ≤ d → a ≤ A →
    Jet (n+6) 0 d A B → Jet (n+6) 0 d M P → Jet (n+3) 0 d A D → Jet (n+3) 0 d M C →
    Jet (n+3) 0 d (normalCost K M (meanCost K M τ)*A*d^3) η ∧
    Jet n 0 d (angleCost n K M (meanCost K M τ)*A*d^6) ξ

theorem Solver.reduced (solve : Solver K τ) (hf : GoodFrequency τ s r)
    (ht : τ ≠ 0) (hs : s ≠ 0) (hm : 1/4 ≤ μ)
    (hd : |(1-μ)/s^2| ≤ M) (hM : 1 ≤ M) (hK : 1 ≤ K)
    (hB : Jet 6 0 1 a B) (hP : Jet 6 0 1 M P)
    (hD : Jet 3 0 1 a D) (hC : Jet 3 0 1 M C)
    (hp : ∀ x, |P x-1| ≤ 1/16) (hc : ∀ x, |C x-τ| ≤ |τ|/4) :
    ∃ ξ η b, ReducedBounds K M τ s r μ a B P D C ξ η b := by
  obtain ⟨B₀,w,hw⟩ := solve hf hs hm (hB.smooth.of_le (by norm_num)) hB.period
  obtain ⟨P₀,z,hz⟩ := solve hf hs hm (hP.smooth.of_le (by norm_num)) hP.period
  obtain ⟨b,t,me,bb,bt,zero⟩ := reduced_means ht hs hm hd hM hK hw hz hB hP hD hC hp hc
  let η := fun x => w x-b*z x+t
  have low : Jet 3 0 1 (normalCost K M (meanCost K M τ)*a*1^3) η :=
    normal_jet hw hz hB hP le_rfl hK bb bt
  have rhs := hD.add (hC.mul low le_rfl)
  obtain ⟨m,i,hi⟩ := solve hf hs (by norm_num : (1:ℝ)/4 ≤ 1) rhs.smooth rhs.period
  have e : m = 0 := zero m hi.data
  subst m
  refine ⟨i,η,b,⟨?_,?_⟩,bb,?_,?_,?_⟩
  · intro x
    have mean : s^2*P₀*b+(1-μ)*t = s^2*B₀ := by
      field_simp at me
      linarith
    unfold η
    linear_combination hw.centered.2.2 x - b * hz.centered.2.2 x + mean
  · intro x
    simpa only [one_mul,sub_zero] using hi.centered.2.2 x
  · simpa only [one_pow,mul_one] using low
  · simpa only [one_pow,mul_one] using angle_jet (n := 0) hi hD hC low le_rfl hK
  intro n d A gd ga jB jP jD jC
  have rp : 0 ≤ meanCost K M τ := by
    unfold meanCost
    have := hP.nonneg
    have : 0 < K := by linarith
    positivity
  have grow := mul_le_mul_of_nonneg_left ga rp
  have full := normal_jet (n := n+3) hw hz jB jP gd hK (bb.trans grow) (bt.trans grow)
  exact ⟨full,angle_jet hi jD jC full gd hK⟩

end CircleEquation
end PlasmaLean.Circular.Construction.Flow
