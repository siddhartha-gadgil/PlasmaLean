/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTailPolarCells

/-! # Reading capped representatives at fixed times and cone vertices -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded.Tail
open Fields MeasureTheory Set Filter Topology Metric Planar Column Sheet MaxwellGroup.Kirchhoff Lateral
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

open Discrepancy.Uniform Discrepancy.Comparison Rel.Kernel.Local.Reaction
variable {X : Fin 6 → Spacetime → Space → ℝ} {T A B L : ℝ}


theorem cut_time (p : 0 ≤ B)
    (box : ∀ i, ∀ᵐ y ∂Discrepancy.phase T L, X i y.1 y.2 ∈ Icc 0 B) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ x : Space, ∀ i,
      cut L A B X i (x,t) = portion L A X i (x,t) := by
  have m := (WithLp.volume_preserving_ofLp ℝ Space).restrict_preimage
    ((measurableSet_Ioo (a:=0) (b:=T)).prod (MeasurableSet.univ (α:=Space)))
  have e : WithLp.ofLp ⁻¹' (Ioo (0:ℝ) T ×ˢ (univ : Set Space)) = Pulse.slab T := by
    ext x
    simp [Pulse.slab]
  rw [e,Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc] at m
  have mp := m.symm (e:=(WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).toHomeomorph.toMeasurableEquiv)
  have q := mp.quasiMeasurePreserving.ae (ae_all_iff.mpr fun i =>
    Measure.ae_ae_of_ae_prod (box i))
  exact (Measure.ae_ae_of_ae_prod q).mono fun _ a =>
    a.mono fun _ b i => cut_eq p (b i)

theorem cut_side (p : 0 ≤ B) (m : ∀ i, Measurable (Function.uncurry (X i)))
    (box : ∀ i, ∀ᵐ y ∂Discrepancy.phase T L, X i y.1 y.2 ∈ Icc 0 B)
    (i : Fin 6) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ x ∂volume.restrict (ball (0:Space) 3),
      discrepancy (cut L A B X i) (x,t) = discrepancy (portion L A X i) (x,t) := by
  have cm := cut_meas (L:=L) (A:=A) (B:=B) (m i)
  have hm := high_meas (L:=L) (A:=A) (m i)
  have ss := measurableSet_eq_fun (discrepancy_meas cm) (discrepancy_meas hm)
  have aux : ∀ᵐ x ∂volume.restrict (ball (0:Space) 3),
      ∀ᵐ t ∂volume.restrict (Icc 0 T),
      discrepancy (cut L A B X i) (x,t) = discrepancy (portion L A X i) (x,t) := by
    filter_upwards with x
    have j := Spatial.roll_ae (x:=x) (P:=fun z => cut L A B X i z = portion L A X i z)
      (measurableSet_eq_fun cm hm) ((cut_time p box).mono fun _ a => a.mono fun _ b => b i)
    filter_upwards [retime j] with t ht
    exact integral_congr_ae ht
  exact Measure.ae_ae_of_ae_prod ((Measure.ae_prod_iff_ae_ae ss).mpr aux |>.mono
    (fun _ a => a) |> Measure.measurePreserving_swap.quasiMeasurePreserving.ae)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded.Tail
