/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnEstimate

/-! # Uniform Lipschitz control for the actual driven fields before the stop -/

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

variable {D S L Z : ℝ} (bd : ∀ y, ‖H y‖ ≤ D)
    (start : Start q M P R x₀) (pr : 0 ≤ R) (pd : 0 < δ)
    (w : Stop q (E k p u) (R+T) P T L S)
    (sl : Slab axis T b W x₀ (RelBackground.coilState v) noField)
    (off : ∀ᵐ z ∂ν, z.1 ∉ band axis R Z → x₀ z = 0)
    (pz : 0 ≤ Z) (span : Z+10+2*T ≤ b) (space : b ≤ R)
    (sg : Pulse.Sample.Singular L rate) (pl : P ≤ L)

include r unit small tangent wide bd start pr pd w sl off pz span space pl

theorem Model.control {B₀ : ℝ} (pos : 0 ≤ B₀)
    (pay : ∀ σ j, Mode σ j →
      slopeBound pm q sg T ρ M N (2 * ceiling q M N D L T) σ j ≤ B₀) :
    Prefix r.signal S (signalBound q (M+T*N) L) B₀ := by
  refine ⟨r.signal_cont,fun _ ht => r.clamped unit start pr pd w ht,?_⟩
  intro σ j l t ht x
  have h := Icc_subset_Icc_right w.le ht
  rcases lt_or_ge (Z+5+t) |x| with d|d
  · exact ⟨0,r.outside unit small pd off pz l h d,by simpa using pos⟩
  obtain ⟨sf,sn⟩ := supported (D := E k p u) (H := B k p noField u) (a := a)
    (h := hr) (pm := pm) r.equation pd pr start.spatial start.momentum
  have e := sl.ray_derivative unit small pd r sf l h (x:=x) (by linarith [h.2])
  refine ⟨_,e,?_⟩
  have k' := four_bump unit
  have i := slide_smooth k'.regular (-x)
  have j' := k'.shift_compact (-x)
  have inside (s : ℝ) (hs : s ∈ Icc 0 t) (y : Space)
      (o : slideχ (four k) (-x) (y-(σ*(s-t)) • axis) ≠ 0) : ‖y‖ ≤ b := by
    have c := k'.shift_norm _ _ o
    rw [abs_neg,← neg_sub t s,mul_neg,abs_neg] at c
    linarith [h.2,l.travel hs]
  rw [Real.norm_eq_abs]
  refine le_trans (slope_estimate pm l sg (D := E k p u) (H := B k p noField u)
    (a := a) (hr := hr) r.equation sf sn w.le pl pd r.box
    (fun _ hs => r.support start pr pd w hs) i j' (k'.shift_mass (-x)) ht ?_ ?_) (pay _ _ l)
  · intro s hs y o
    have a' := inside s hs y o
    have u' := r.bound unit small tangent wide bd start pr pd w (Icc_subset_Icc_right ht.2 hs)
      (mem_closedBall_zero_iff.mpr (by linarith : ‖y‖ ≤ R+T))
    linarith [u'.1,u'.2]
  intro s hs
  have hs' := Icc_subset_Icc_right h.2 hs
  exact (sl.parallel unit small pd r hs').side pm sf hs' l i j'
    (fun y o => by linarith [inside s hs y o])

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
