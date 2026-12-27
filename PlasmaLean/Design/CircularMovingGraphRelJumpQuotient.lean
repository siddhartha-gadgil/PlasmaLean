/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelJumpBalance

/-! # Angular dissipation for mild transport solutions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.RelJump
open Fields MeasureTheory Set Filter Topology WaveZone Bath Burn.Rel.Mild
open scoped ENNReal RealInnerProductSpace NNReal

namespace Law
variable {P : Type} [MeasurableSpace P] {μ : Measure P} [SFinite μ] (Y : Law μ)
local notation "ρ" => Measure.prod (volume : Measure Space) μ

omit [SFinite μ] in
theorem multiplier {w : Space × P → ℝ} (m : Measurable w) {C : ℝ} (b : ∀ z, ‖w z‖ ≤ C) :
    ∃ A : PhaseL2 μ →L[ℝ] PhaseL2 μ, (∀ u, ∀ᵐ z ∂ρ, A u z = w z * u z) ∧
      ∀ u, ‖A u‖ ≤ C * ‖u‖ := by
  have l (u : PhaseL2 μ) : MemLp (fun z => w z * u z) 2 ρ :=
    (Lp.memLp u).of_le_mul (c := C)
      (m.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u))
      (ae_of_all _ fun z => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (b z) (norm_nonneg _))
  let D (u : PhaseL2 μ) := (l u).toLp _
  have e (u : PhaseL2 μ) : ∀ᵐ z ∂ρ, D u z = w z * u z := (l u).coeFn_toLp
  let A : PhaseL2 μ →ₗ[ℝ] PhaseL2 μ := {
    toFun := D
    map_add' := by
      intro u v
      apply Lp.ext
      filter_upwards [e (u+v),e u,e v,Lp.coeFn_add u v,Lp.coeFn_add (D u) (D v)]
        with z a d g j r
      rw [a,r,j,Pi.add_apply,Pi.add_apply,d,g,mul_add]
    map_smul' := by
      intro c u
      apply Lp.ext
      filter_upwards [e (c • u),e u,Lp.coeFn_smul c u,Lp.coeFn_smul c (D u)]
        with z a d j r
      rw [a,RingHom.id_apply,r,j,Pi.smul_apply,Pi.smul_apply,d,smul_eq_mul,smul_eq_mul]
      ring }
  have est (u) : ‖A u‖ ≤ C * ‖u‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [e u] with z d
    change ‖D u z‖ ≤ _
    rw [d,norm_mul]
    exact mul_le_mul_of_nonneg_right (b z) (norm_nonneg _)
  exact ⟨A.mkContinuous C est,e,est⟩

theorem axis_bound {δ : ℝ} (pd : 0 < δ) (k : Turn) (u : PhaseL2 μ) :
    ‖Y.pull 2 k u - u‖ ^ 2 ≤ 12 * δ * Y.loss δ u := by
  rw [loss,Y.dissipation,← mul_assoc,mul_one_div_cancel (by positivity : 12 * δ ≠ 0),one_mul]
  exact Finset.single_le_sum (f := fun j => ‖Y.pull 2 j u - u‖ ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ k)

end Law

variable {ι : Type} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    {ν : ι → ℝ → ℝ} (h : ∀ i, Measurable (ν i)) {δ α : ℝ}
local notation "X" => PhaseL2 (species ι)
local notation "σ" => Measure.prod (volume : Measure Space) (species ι)

theorem quotient (pd : 0 < δ) (pa : 0 < α) (small : 6 * α * δ ≤ 1)
    {w : Space × ι × Space → ℝ} (m : Measurable w) (b : ∀ z, ‖w z‖ ≤ 1)
    (lower : ∀ z, w z ≠ 0 → α ≤ ν z.2.1 ‖z.2.2‖) (k : Turn) :
    ∃ Q : X →L[ℝ] X, (∀ u, ∀ᵐ z ∂σ, Q u z = w z * (multi h δ).jump k u z /
      angularStep (ν z.2.1 ‖z.2.2‖) δ) ∧
      ∀ u, α * ‖Q u‖ ^ 2 ≤ 2 * (multi h δ).loss δ u := by
  let θ (z : Space × ι × Space) := angularStep (ν z.2.1 ‖z.2.2‖) δ
  have mt : Measurable θ := by
    have a : Measurable (fun z : ι × Space => angularStep (ν z.1 ‖z.2‖) δ) :=
      measurable_from_prod_countable_right fun i => (measurable_angle (h i) δ).comp measurable_norm
    exact a.comp measurable_snd
  let D := 6 * α * δ
  have pos : 0 < D := by unfold D; positivity
  have bd (z) : ‖(w / θ) z‖ ≤ 1 / Real.sqrt D := by
    rw [Pi.div_apply]
    by_cases hz : w z = 0
    · rw [hz,zero_div,norm_zero]; positivity
    have le : Real.sqrt D ≤ θ z := by
      refine le_min ?_ (Real.sqrt_le_sqrt ?_)
      · exact (Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa [D] using small⟩)
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (lower z hz)
          (by norm_num : (0:ℝ) ≤ 6)) pd.le
    rw [norm_div,Real.norm_of_nonneg ((Real.sqrt_nonneg _).trans le)]
    exact (div_le_div_of_nonneg_right (b z) ((Real.sqrt_nonneg _).trans le)).trans
      (one_div_le_one_div_of_le (Real.sqrt_pos.2 pos) le)
  obtain ⟨A,e,r⟩ := Law.multiplier (μ := species ι) (m.div mt) bd
  refine ⟨A.comp (((multi h δ).pull 2 k).toContinuousLinearMap - ContinuousLinearMap.id ℝ _),?_,?_⟩
  · intro u
    filter_upwards [e ((multi h δ).pull 2 k u - u),Lp.coeFn_sub ((multi h δ).pull 2 k u) u,
      (multi h δ).pull_ae 2 k u] with z l a d
    change A ((multi h δ).pull 2 k u - u) z = w z * _ / θ z
    rw [l,Pi.div_apply,a,Pi.sub_apply,d,Function.comp_apply,Law.jump]
    ring
  intro u
  let v := (multi h δ).pull 2 k u - u
  change α * ‖A v‖ ^ 2 ≤ _
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (r v) 2) pa.le).trans ?_
  rw [mul_pow,div_pow,one_pow,Real.sq_sqrt pos.le,← mul_assoc]
  refine (mul_le_mul_of_nonneg_left ((multi h δ).axis_bound pd k u) (by positivity :
    0 ≤ α * (1 / D))).trans_eq ?_
  unfold D
  field_simp
  ring

/-- The localized angular difference quotients in the kinetic approximation have
a stepsize-independent time-integrated bound, with the exact source work. -/
theorem integrated (pd : 0 < δ) (pa : 0 < α) (small : 6 * α * δ ≤ 1)
    {w : Space × ι × Space → ℝ} (m : Measurable w) (b : ∀ z, ‖w z‖ ≤ 1)
    (lower : ∀ z, w z ≠ 0 → α ≤ ν z.2.1 ‖z.2.2‖) (k : Turn)
    {U : ℝ → ℝ → X →ₗᵢ[ℝ] X} {F : ℝ → X → X} {x₀ : X} {f S : ℝ → X}
    {T ρ : ℝ} {K : ℝ≥0} (e : Solves U ρ F x₀ T f) (a : Gain F K T)
    (g : Streaming U) (p : 0 ≤ T) (c : Continuous S)
    (j : ∀ t ∈ Icc 0 T, F t (f t) - ρ • f t = (multi h δ).generator 2 δ (f t) + S t) :
    ∃ Q : X →L[ℝ] X, (∀ u, ∀ᵐ z ∂σ, Q u z = w z * (multi h δ).jump k u z /
      angularStep (ν z.2.1 ‖z.2.2‖) δ) ∧
      ‖f T‖ ^ 2 + α * (∫ t in (0:ℝ)..T, ‖Q (f t)‖ ^ 2) ≤
        ‖x₀‖ ^ 2 + 2 * (∫ t in (0:ℝ)..T, ⟪S t,f t⟫) := by
  obtain ⟨Q,l,r⟩ := quotient h pd pa small m b lower k
  refine ⟨Q,l,?_⟩
  rw [← (multi h δ).budget δ e a g p c j,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  refine add_le_add le_rfl (intervalIntegral.integral_mono_on p ?_ ?_ fun t _ => r (f t))
  · exact (continuous_const.mul ((Q.continuous.comp e.cont).norm.pow 2)).intervalIntegrable ..
  · exact (continuous_const.mul ((multi h δ).loss_cont δ e.cont)).intervalIntegrable ..

end PlasmaLean.Circular.Construction.Flow.Persist.RelJump
