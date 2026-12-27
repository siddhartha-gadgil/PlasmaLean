/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnStop

/-! # Uniform lifetime and bounded Lorentz fields in an occupied column -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff

variable {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i} {T ρ M N P R W h b : ℝ}
    {G : ℝ → Cell → Cell} {a : Source q T ρ M N P G}
    {rate : Fin 6 → ℝ → ℝ} {hr : ∀ i, Measurable (rate i)} {δ : ℝ}
    {p : 0 ≤ T} {k : MaxwellGroup.Kernel}
    {x₀ : Total} {u : History T} {f : ℝ → Total}
    {H : ℝ → Space} {v : MemLp (traceField axis W H) 2 volume}
    (r : Model m q pm k p noField axis W (ρ+δ⁻¹) M N P R (a.gain hr δ)
      x₀ (RelBackground.coilState v) u f)
    (unit : k.UnitAt h) (small : h ≤ 1) (tangent : ∀ z, H z 2 = 0)
    (wide : (R+T+T+1)+T+2+2*(R+T+T+1) ≤ W)

variable {D S L t : ℝ} (bd : ∀ y, ‖H y‖ ≤ D)
    (start : Start q M P R x₀) (pr : 0 ≤ R) (pd : 0 < δ)
    (w : Stop q (E k p u) (R+T) P T L S)

include r start pr pd w in
theorem Model.support (ht : t ∈ Icc 0 S) :
    ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → f t z = 0 := by
  have i := momentum pm (E k p u) (B k p noField u) a hr pd pr
    ((peak_cont (E k p u) (R+T)).const_mul ‖q‖)
    (fun _ _ _ hx => mul_le_mul_of_nonneg_left (le_peak _ hx) (norm_nonneg _))
    start.spatial start.momentum r.equation (Icc_subset_Icc_right w.le ht)
  exact i.mono fun _ d j => d fun e => j (closedBall_subset_closedBall (w.bound t ht) e)

include r in
theorem Model.uniform_box (ht : t ∈ Icc 0 T) : Box (M+T*N) (f t) := by
  filter_upwards [r.box t ht] with z d
  exact ⟨d.1,d.2.trans (add_le_add_right (mul_le_mul_of_nonneg_right ht.2 a.safe.growth) _)⟩

def ceiling (q : Fin 6 → ℝ) (M N D L T : ℝ) := D + 2*(signalBound q (M+T*N) L*T)

include r start pr pd w unit

theorem Model.clamped (ht : t ∈ Icc 0 S) (y : ℝ) :
    ‖r.signal (t,y)‖ ≤ signalBound q (M+T*N) L :=
  r.signal_bound unit (add_nonneg a.safe.start.le (mul_nonneg p a.safe.growth))
    (r.uniform_box (Icc_subset_Icc_right w.le ht)) (r.support start pr pd w ht) _

include tangent small wide bd

theorem Model.bound (ht : t ∈ Icc 0 S)
    {x : Space} (hx : x ∈ closedBall (0:Space) (R+T)) :
    ‖(E k p u).val t x‖ ≤ ceiling q M N D L T ∧
    ‖(B k p noField u).val t x‖ ≤ ceiling q M N D L T := by
  have j : Planar.Line.Incident (profile k (RelBackground.coilState v)) D :=
    ⟨(profile_cont _ _).measurable, profile_bound v unit bd⟩
  obtain ⟨e,h⟩ := r.planar unit small tangent wide (Icc_subset_Icc_right w.le ht) hx
  rw [e,h]
  have d := line_cost (J := r.signal) j ht.1
    (fun _ l y => r.clamped unit start pr pd w (Icc_subset_Icc_right ht.2 l) y) ⟪x,axis⟫
  have c := (norm_nonneg _).trans (r.clamped unit start pr pd w ht 0)
  have l : D + 2*(signalBound q (M+T*N) L*t) ≤ ceiling q M N D L T := by
    unfold ceiling
    gcongr
    exact ht.2.trans w.le
  exact ⟨d.1.trans l,d.2.trans l⟩

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
