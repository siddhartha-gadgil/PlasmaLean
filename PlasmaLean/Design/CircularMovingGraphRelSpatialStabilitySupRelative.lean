/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupVolterra

/-! # Retarded response to a signed local source on a time horizon -/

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


/-- All support and size conditions concern the horizon only. Spatial localization
is confined to the three error bounds. The absolute field size may be large. -/
structure Relative (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i)
    (h : ∀ i, Measurable (rate i)) (L S X B : ℝ)
    {T : ℝ} (k : MaxwellGroup.Kernel) (p : 0 ≤ T)
    (u : MaxwellGroup.History T) (D : Flight.Field) (δ : ℝ) (f g : ℝ → Total)
    (b : Space) (J A l I U : ℝ) : Prop where
  path : Signed T m q pm (Species.E k p u) (Species.B k p D u) f (signedSource h δ f g)
  step : 0 < δ
  horizon : A ≤ T
  stop : A ≤ S
  exponent : 0 < l
  fixed : ∃ H, (∀ s x, ‖D.val s x‖ ≤ H) ∧ ∀ s ∈ Icc 0 A, Retarded.size k p u H s ≤ X
  positive : 0 ≤ I ∧ 0 ≤ U ∧ 0 ≤ B
  support : ∀ s ∈ Icc 0 A, Cutoff L (f s)
  reach : ∀ s ∈ Ioo 0 A, Cutoff L (g s)
  initial : LocalBound (ball b J) I (f 0)
  phase : Bound b J A l U f
  source : ∀ s ∈ Ioo 0 A, LocalBound (ball b (J-s)) (B*U*Real.exp (l*s)) (g s)

theorem normal_bound (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ)
    (e : Smooth F) (cc : ∀ i, Continuous (c i))
    (h : ∀ i, Measurable (rate i)) (sg : Sample.Singular L rate) (S X B : ℝ) :
    ∃ Z ≥ 0, ∀ {T : ℝ} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {u : MaxwellGroup.History T}
      {D : Flight.Field} {δ : ℝ} {f g : ℝ → Total} {b : Space} {J A l I U : ℝ},
      Relative m q pm h L S X B k p u D δ f g b J A l I U →
      ∀ {κ : Space → ℝ} {t : ℝ}, Probe b J t κ → t ∈ Icc 0 A → ∀ w : Ray,
        |(∫ s in (0:ℝ)..t, Pulse.moment (Retarded.light κ t w c F) s (f s)) -
          ∫ s in (0:ℝ)..t, Pulse.moment (Retarded.light κ t w 0 (tangential m F)) s (f s)| ≤
        Z*I + Z*U*Real.exp (l*t)/l := by
  obtain ⟨R,pr,y⟩ := ray_bound pm e L S
  obtain ⟨W,pw,v⟩ := work_bound pm q e cc L S X
  obtain ⟨Y,py,z⟩ := angular_bound pm e h sg S
  let Z := R+W+R*|B|+Y
  have pz : 0 ≤ Z := by unfold Z; positivity
  have l₀ : R ≤ Z := by unfold Z; linarith [mul_nonneg pr (abs_nonneg B)]
  refine ⟨Z,pz,?_⟩
  intro T k p u D δ f g b J A l I U a κ t i ht w
  have ht' : t ∈ Icc 0 T := Icc_subset_Icc_right a.horizon ht
  have st : t ≤ S := ht.2.trans a.stop
  obtain ⟨pi,pu,pb⟩ := a.positive
  obtain ⟨H,hd,hx⟩ := a.fixed
  rw [a.path.balance e cc i.smooth ht' w,add_comm (Z*I)]
  refine (abs_sub ..).trans (add_le_add ?_ ?_)
  · apply exponential_integral ht.1 a.exponent (mul_nonneg pz pu)
    intro s hs
    have d : s ∈ Icc 0 t := Ioo_subset_Icc_self hs
    have g₀ : s ∈ Ioo 0 A := ⟨hs.1,hs.2.trans_le ht.2⟩
    have c₀ := Ioo_subset_Icc_self g₀
    have st' : |t-s| ≤ S := by
      rw [abs_of_nonneg (sub_nonneg.mpr d.2)]
      exact (sub_le_self _ d.1).trans st
    have r := a.phase s c₀
    have o := a.support s c₀
    have j₁ := y i d (by positivity) (a.source s g₀) (a.reach s g₀) st' w
    have j₂ := z i d (by positivity) r o a.step st' w
    have j₃ := v i d (by positivity) r o st' k p u hd (hx s c₀) w
    rw [a.path.net e i (Icc_subset_Icc_right a.horizon c₀) o w]
    apply (abs_sub ..).trans
    refine (add_le_add j₃ ((abs_add_le ..).trans (add_le_add j₁ j₂))).trans ?_
    unfold Z
    rw [abs_of_nonneg pb]
    linarith only [mul_nonneg (mul_nonneg pr pu) (Real.exp_pos (l*s)).le]
  have i₀ : (0:ℝ) ∈ Icc 0 t := ⟨le_rfl,ht.1⟩
  exact (y i i₀ pi (by simpa using a.initial) (a.support 0 ⟨le_rfl,ht.1.trans ht.2⟩)
    (by rwa [sub_zero,abs_of_nonneg ht.1]) w).trans (mul_le_mul_of_nonneg_right l₀ pi)

end Supremum

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
