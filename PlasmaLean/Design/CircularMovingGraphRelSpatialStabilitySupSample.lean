/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupWeak

/-! # Transferring essential estimates to the sampled space-time coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {M P' : ℝ} {I O : Set Space}
    {s : Sensors} {Λ : ℝ} {b : Space}
    {Y : Pulse.Exterior.Profile} {V' : ℝ → Cell}
    {u : ℝ → Space → Cell}

open Pulse SheetRun


namespace Stability

variable {d : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol}

variable {pt : (0:ℝ) ≤ 10}
    {r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol}
    {d J : ℝ}

namespace Supremum

open Rel.Transfer.Sensors (shift)
variable {X C C₀ : ℝ}


theorem cone_ae {w : Spacetime × Space → Prop}
    (m : MeasurableSet {z | w z}) :
    (∀ᵐ z ∂coneMeasure T b d L, w z) ↔
    ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) T),
    ∀ᵐ x ∂volume.restrict (ball b d),
    ∀ᵐ p ∂Average.ν L, w (WithLp.toLp 2 (t,x),p) := by
  let μ := volume.restrict (Ioo (0:ℝ) T)
  let σ := volume.restrict (ball b d)
  let τ := Average.ν L
  let F := fun z : ℝ × Space × Space => (WithLp.toLp 2 (z.1,z.2.1),z.2.2)
  have a : MeasurePreserving F (μ.prod (σ.prod τ)) (coneMeasure T b d L) :=
    (window_preserves.prod (MeasurePreserving.id τ)).comp
      (MeasurePreserving.symm _ (measurePreserving_prodAssoc μ σ τ))
  have j : MeasurableSet {z | w (F z)} := m.preimage a.measurable
  rw [← a.map_eq,ae_map_iff a.measurable.aemeasurable m,Measure.ae_prod_iff_ae_ae j]
  have h (t : ℝ) :
      (∀ᵐ z ∂σ.prod τ, w (F (t,z))) ↔ ∀ᵐ x ∂σ, ∀ᵐ p ∂τ, w (WithLp.toLp 2 (t,x),p) :=
    Measure.ae_prod_iff_ae_ae (j.preimage (measurable_const.prodMk measurable_id))
  exact eventually_congr (Eventually.of_forall h)

theorem Sampled.slot (a₂ : Sampled r V' b d C)
    (ref : ReferenceCell a s P 10 L Y V') (i : Fin 6) :
    ∀ᶠ n in atTop, ∀ᵐ z ∂coneMeasure 10 b d L,
      |aligned (fun n => (r.run n).time) r.Y (fun _ => 0) r.z i n z.1 z.2 -
        Y i (z.1.fst,z.2)| ≤ C := by
  filter_upwards [r.sample.mono.tendsto_atTop.eventually (a₂.and r.full)] with n h
  have m := (r.sample.observations.joint i n).sub ((ref.smooth i).continuous.measurable.comp
    (show Measurable (fun z : Spacetime × Space => (z.1.fst,z.2)) by fun_prop))
  apply (cone_ae (by
    simp only [← Real.norm_eq_abs]
    exact measurableSet_le m.norm measurable_const)).mpr
  have hit : 10 ≤ (r.run (r.z n)).time := h.2.ge
  have sub : Ioo (0:ℝ) 10 ⊆ Ioc 0 (r.run (r.z n)).time := Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right hit)
  have obs := read_rep 0 (fun i => r.sample.represents i (r.z n))
  filter_upwards [ae_mono (Measure.restrict_mono sub le_rfl) obs,
    ae_restrict_mem measurableSet_Ioo] with t e ht
  have j := Ioo_subset_Icc_self ht
  filter_upwards [ae_restrict_of_ae e,ae_restrict_of_ae (h.1 t j).1,
    ae_restrict_of_ae (RelFiber.curry_ae ENNReal.one_ne_top ((r.run (r.z n)).f t)),
    ae_restrict_mem measurableSet_ball] with x l k w hx
  apply ae_restrict_of_ae
  filter_upwards [l i,species_ae (k hx) i,species_ae w i,
    species_ae (ref.agrees t j) i] with p y c a z
  rw [aligned_eq (x:=WithLp.toLp 2 (t,x))
    (show t ∈ Ioo 0 (r.run (r.z n)).time from Ioo_subset_Ioo_right hit ht)]
  change atPoint ((r.run (r.z n)).f t) x (i,p) = (r.run (r.z n)).f t (x,i,p) at a
  rw [a,z] at c
  rw [add_zero] at y
  rw [y] at c
  exact c

end Supremum

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
