/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExteriorGap
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyFiber
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancySample
public import PlasmaLean.Design.CircularMovingGraphRelColumnSheetCells
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyGradient

/-! # Square control on every species slice -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

namespace Discrepancy.Exterior
open Column Column.Sheet Column.Change Wedge.Remove
open Rel.Kernel Rel.Kernel.Local.Reaction Planar
open Average (Spacetime)
open Transport

open Pulse.Discrepancy.Comparison GraphMetric.PlanarCap
variable {a b : Space} {L R t : ℝ} {w : Total} {V : Cell} {Y : Pulse.Exterior.Profile}
    {F : Comparison.Profile}

theorem one_slice (m : MemLp (⇑w) 2 Species.ν) (v : MemLp (⇑V) 2 Species.μ)
    (eq : ⇑V =ᵐ[Species.μ] Pulse.Exterior.value Y t)
    (e : At b w F) (i : Fin 6) :
    (∫ x in ball a R, ∫ p, |F i (x,p) - Y i (t,p)|^2 ∂Average.ν L) ≤
    phaseDistance b a R w Y t := by
  let d := volume.restrict (ball a R)
  have : IsFiniteMeasure d := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have u : MemLp (fun z => w (GraphMetric.PlanarCap.shifted b z)) 2 (d.prod Species.μ) := by
    unfold d
    rw [Measure.restrict_prod_eq_prod_univ]
    exact (m.comp_measurePreserving (shift_mp b)).restrict _
  have y : MemLp (fun z : Species.Phase => V z.2) 2 (d.prod Species.μ) := by
    apply (memLp_two_iff_integrable_sq (v.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd)).mpr
    have j := (memLp_two_iff_integrable_sq v.aestronglyMeasurable).mp v
    simpa only [one_mul] using! (integrable_const (μ:=d) (1:ℝ)).mul_prod j
  let h := fun z : Species.Phase => (w (GraphMetric.PlanarCap.shifted b z) - V z.2)^2
  have j : Integrable h (d.prod Species.μ) :=
    (memLp_two_iff_integrable_sq (u.sub y).aestronglyMeasurable).mp (u.sub y)
  have p : phaseDistance b a R w Y t = ∫ z, h z ∂d.prod Species.μ := by
    unfold phaseDistance
    change (∫ z, _ ∂((volume.prod Species.μ).restrict (ball a R ×ˢ univ))) = _
    rw [← Measure.restrict_prod_eq_prod_univ]
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae eq] with z hz
    simp only [h,hz,Real.norm_eq_abs,sq_abs]
  rw [p,integral_prod _ j]
  apply integral_mono_of_nonneg (ae_of_all _ fun x => integral_nonneg fun p => sq_nonneg _)
    j.integral_prod_left
  filter_upwards [j.prod_right_ae,ae_restrict_of_ae e] with x hx ex
  rw [integral_prod _ hx,integral_count]
  refine le_trans ?_ (Finset.single_le_sum (f:=fun k => ∫ p, h (x,k,p))
    (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ i))
  have m := Measure.ae_count_iff.mp hx.prod_right_ae i
  refine le_trans ?_ (setIntegral_le_integral (s:=closedBall (0:Space) L) m
    (ae_of_all _ fun _ => sq_nonneg _))
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (ex i),ae_restrict_of_ae (species_ae eq i)] with p hp hm
  simp only [h,GraphMetric.PlanarCap.shifted,add_comm b x,hp,hm,Pulse.Exterior.value,sq_abs]

variable {A S C : ℝ} {τ : ℕ → ℝ} {f : ℕ → ℝ → Total} {B : ℕ → Space}
    {s : Rel.Transfer.Sensors} {par : Parameters} {g : Fin 6 → Spacetime → Space → ℝ}
    {H : Fin 6 → ℕ → Spacetime → Space → ℝ} {z : ℕ → ℕ}
    {X : Fin 6 → Spacetime → Space → ℝ} {U : ℝ → Cell}

theorem sample_slice (w : Sample τ f S L C B s par H z g) (i : Fin 6) (n : ℕ)
    (reach : A ≤ τ (z n))
    (sq : ∀ t ∈ Icc 0 A, MemLp (⇑(f (z n) t)) 2 Species.ν)
    (v : ∀ t ∈ Icc 0 A, MemLp (⇑(U t)) 2 Species.μ)
    (eq : ∀ t ∈ Icc 0 A, ⇑(U t) =ᵐ[Species.μ] Pulse.Exterior.value Y t)
    (ex : ∀ᵐ x ∂volume.restrict (window A a R), ∀ᵐ p, X i x p = Y i (x.fst,p)) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 A),
      (∫ x in ball a R, ∫ p, |aligned τ H B z i n (WithLp.toLp 2 (t,x)) p -
        X i (WithLp.toLp 2 (t,x)) p|^2 ∂Average.ν L) ≤
      phaseDistance (B (z n)) a R (f (z n) t) Y t := by
  have sub : Ioo (0:ℝ) A ⊆ Ioc 0 (τ (z n)) :=
    Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right reach)
  have m := read_rep (B (z n)) (fun i => w.represents i (z n))
  filter_upwards [ae_mono (Measure.restrict_mono sub le_rfl) m,ae_restrict_mem measurableSet_Ioo,
    Measure.ae_ae_of_ae_prod (window_preserves.quasiMeasurePreserving.ae ex)] with t h ht j
  have u := Ioo_subset_Icc_self ht
  refine le_trans (le_of_eq ?_) (one_slice (a:=a) (R:=R) (L:=L) (sq t u) (v t u) (eq t u) h i)
  apply integral_congr_ae
  filter_upwards [j] with x hx
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hx] with p hp
  rw [hp,aligned_eq (x:=WithLp.toLp 2 (t,x)) (show t ∈ Ioo 0 (τ (z n)) from
    Ioo_subset_Ioo_right reach ht)]
  rfl

end Discrepancy.Exterior
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
