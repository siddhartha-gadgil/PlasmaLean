/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyUniformTrace
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTraceUniformCone

/-! # Uniform angular bounds under arbitrary translations of a smooth test -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Uniform
open Fields MeasureTheory Set Filter Topology Metric Planar Column Sheet Discrepancy.Comparison Lateral
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

open Sample Spatial
variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    {φ χ : Weight}

theorem shifted_stream (a : Space) (c : ∀ i, ContDiff ℝ 1 (χ i))
    (m q : Fin 6 → ℝ) (D H : Flight.Field) (t : ℝ) (x : Space) (z : Species.Momentum) :
    eval (stream m q D H (offsetTest a χ)) t (x,z) =
    fderiv ℝ (χ z.1) (t,x-a,z.2) (1,Flight.force (m z.1) (q z.1) D H t (x,z.2)) := by
  have e : offsetTest a χ z.1 = fun y => χ z.1 (y - (0,a,(0:Space))) := by
    ext y
    change χ z.1 _ = χ z.1 (y.1-0,y.2.1-a,y.2.2-0)
    simp
  unfold eval stream
  let y := (t,x,z.2)
  let b := ((0:ℝ),a,(0:Space))
  have d := (((c z.1).differentiable one_ne_zero (y-b)).hasFDerivAt.comp y
    ((hasFDerivAt_id (𝕜:=ℝ) y).sub_const b)).fderiv
  have eq : y-b = (t,x-a,z.2) := by ext <;> simp [y,b]
  rw [eq,ContinuousLinearMap.comp_id] at d
  rw [e]
  exact congrArg (fun l : ℝ × Point →L[ℝ] ℝ => l (1,Flight.force (m z.1) (q z.1) D H t (x,z.2))) d

theorem shifted_generator (c : ∀ i, ContDiff ℝ 2 (χ i)) (j : Test χ)
    {K : Set Spacetime} (cp : IsCompact K)
    {L ε : ℝ} (pe : 0 < ε) (b : Sample.Singular L rate)
    (h : ∀ i, Measurable (rate i)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ a : Space, ∀ δ > 0, ∀ t, ∀ᵐ z ∂ν,
      WithLp.toLp 2 (t,z.1-a) ∈ K → ε ≤ ‖z.2.2‖ → ‖z.2.2‖ ≤ L →
      |(multi h δ).generator 1 δ ((offset_test a j).density t) z| ≤ A := by
  obtain ⟨A,p,f⟩ := j.generator_bound (h:=h) c cp pe b
  refine ⟨A,p,?_⟩
  intro a δ pd t
  have m := (measurePreserving_sub_right volume a).prod (MeasurePreserving.id Species.μ)
  filter_upwards [m.quasiMeasurePreserving.ae (f δ pd t),
    m.quasiMeasurePreserving.ae (j.density_generator (h:=h) (δ:=δ) t),
    (offset_test a j).density_generator (h:=h) (δ:=δ) t] with z k e u
  rw [u]
  rw [e] at k
  exact k

theorem shifted_drift (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ) (A : ℝ)
    (c : ∀ i, ContDiff ℝ 1 (χ i)) (s : ∀ i, HasCompactSupport (χ i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Space) (D H : Flight.Field) (t : ℝ) (x : Space),
      ‖D.val t x‖ ≤ A → ‖H.val t x‖ ≤ A → ∀ z,
      |eval (stream m q D H (offsetTest a χ)) t (x,z)| ≤ C := by
  obtain ⟨J,j,d⟩ := uniform_deriv c s
  obtain ⟨B,b,l⟩ := uniform_force pm q A
  have nb : 0 ≤ B := zero_le_one.trans b
  refine ⟨J*B,by positivity,?_⟩
  intro a D H t x u v z
  rw [shifted_stream a c,← Real.norm_eq_abs]
  refine ((fderiv ℝ (χ z.1) (t,x-a,z.2)).le_opNorm _).trans
    (mul_le_mul (d _ _) ?_ (norm_nonneg _) j)
  rw [Prod.norm_def,norm_one]
  exact max_le b (l D H t x u v _ _)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Uniform
