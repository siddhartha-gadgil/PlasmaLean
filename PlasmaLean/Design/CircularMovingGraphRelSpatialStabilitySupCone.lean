/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupRelative

/-! # Two-scale signed Maxwell response independent of both meshes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Mild.Pulse Pulse.Retarded MaxwellGroup.Kirchhoff
open Average (V V_smooth)

namespace Stability

namespace Supremum


variable {x₀ : Total} {T ρ P M N R J δ l B : ℝ}
    {G : ℝ → Cell → Cell} {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i}
    {D H : Flight.Field} {a : Mild.Source q T ρ M N P G}
    {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {χ : Pulse.Weight} {Y : Pulse.Exterior.Profile} {V₀ : ℝ → Cell}
    {b : Space} {t : ℝ} {f g : ℝ → Total}

variable {A L I E K W U C : ℝ}

variable {F : Symbol} {c : Retarded.Profile} {κ : Space → ℝ}

variable {k : MaxwellGroup.Kernel} {p : 0 ≤ T}
    {u₀ : MaxwellGroup.State} {u : MaxwellGroup.History T}

open Rel.Kernel.Local.Reaction (allSlots)

variable {x : Total} {s S X : ℝ}


theorem cone_bound (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ)
    (e : Smooth F) (cc : ∀ i, Continuous (c i))
    (h : ∀ i, Measurable (rate i)) (sg : Sample.Singular L rate) (S X B : ℝ) :
    ∃ Z ≥ 0, ∀ {T : ℝ} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {u : MaxwellGroup.History T}
      {D : Flight.Field} {δ : ℝ} {f g : ℝ → Total} {b : Space} {J A l I U : ℝ},
      Relative m q pm h L S X B k p u D δ f g b J A l I U →
      ∀ {κ : Space → ℝ} {t : ℝ}, Probe b J t κ → t ∈ Icc 0 A →
        |1/(4*Real.pi) * (∫ s in (0:ℝ)..t, ∫ w : Ray,
          Pulse.moment (Retarded.light κ t w c F) s (f s) ∂sphereLaw)| ≤
        Z*(I + U*Real.exp (l*t)/l) := by
  obtain ⟨M,pm₀,m₀⟩ := normal_bound pm q e cc h sg S X B
  obtain ⟨N,pn,n⟩ := tangent_bound pm e L
  let Z := |1/(4*Real.pi)| * (sphereLaw.real univ*M + N)
  refine ⟨Z,by unfold Z; positivity,?_⟩
  intro T k p u D δ f g b J A l I U a κ t i ht
  let Q := M*I + M*U*Real.exp (l*t)/l
  let Y := fun w s => Pulse.moment (Retarded.light κ t w c F) s (f s)
  let V := fun w s => Pulse.moment (Retarded.light κ t w 0 (tangential m F)) s (f s)
  have ht' := Icc_subset_Icc_right a.horizon ht
  have y := interchange (F := fun w : Ray => Y w)
    (a.path.moments (light_family e cc i.smooth t)) ht'
  have v := interchange (F := fun w : Ray => V w) (a.path.moments (light_family (c := 0)
    (tangential_smooth pm e) (fun _ => continuous_const) i.smooth t)) ht'
  have d : |(∫ s in (0:ℝ)..t, ∫ w : Ray, Y w s ∂sphereLaw) -
      (∫ s in (0:ℝ)..t, ∫ w : Ray, V w s ∂sphereLaw)| ≤ sphereLaw.real univ * Q := by
    rw [y.2,v.2,← integral_sub y.1 v.1,← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (integrable_const Q) ?_).trans_eq ?_
    · filter_upwards with w
      rw [Real.norm_eq_abs]
      exact m₀ a i ht w
    rw [integral_const,smul_eq_mul]
  obtain ⟨pi,pu,_⟩ := a.positive
  have z : |∫ s in (0:ℝ)..t, ∫ w : Ray, V w s ∂sphereLaw| ≤ N*U*Real.exp (l*t)/l := by
    apply exponential_integral ht.1 a.exponent (mul_nonneg pn pu)
    intro s hs
    have k := Ioo_subset_Icc_self hs
    have d := Icc_subset_Icc_right ht.2 k
    rw [mul_assoc]
    exact n i k (by positivity) (a.phase s d) (a.support s d)
  unfold Z
  rw [abs_mul,mul_assoc |1/(4*Real.pi)|]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have e₁ := (abs_sub_abs_le_abs_sub _ _).trans d
  change |∫ s in (0:ℝ)..t, ∫ w : Ray, Y w s ∂sphereLaw| ≤ _
  unfold Q at e₁
  simp only [div_eq_mul_inv] at z e₁ ⊢
  linarith only [z,e₁,mul_nonneg pn pi]

end Supremum

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
