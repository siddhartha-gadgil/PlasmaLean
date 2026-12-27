/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancySource

/-! # Signed physical source in the approximating kinetic evolution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open Flight Flight.Species Rel.Transfer Kernel.Local.Reaction Column.Change
open Average (Spacetime)
open scoped ENNReal

variable {T A L M N W : ℝ} {s : Sensors} {P : Parameters} {b : Calibrated}
    {f : ℝ → Total} {q : Fin 6 → ℝ} {F : Fin 6 → Spacetime → Space → ℝ}


structure Law (A L : ℝ) (s : Sensors) (P : Parameters) (b : Calibrated)
    (F Q : Fin 6 → Spacetime → Space → ℝ) : Prop where
  meas : ∀ i, Measurable (Function.uncurry (Q i))
  bound : ∃ N ≥ 0, ∀ i z p, ‖Q i z p‖ ≤ N
  support : ∃ R ≥ L, ∀ i z p, p ∉ closedBall (0:Space) R → Q i z p = 0
  stop : ∀ᵐ z ∂volume.restrict (Pulse.slab A), StoppedCell P s L (cellsOf L F z)
  eq : ∀ᵐ z ∂volume.restrict (Pulse.slab A), ∀ i, ∀ᵐ p,
    Q i z p = rawLaw b P (cellsOf L F z) (i,p)

theorem law_exists (mf : ∀ i, Measurable (Function.uncurry (F i)))
    (h : ∀ᵐ z ∂volume.restrict (Pulse.slab A), OnBall P s L (fun i => F i z))
    (b : Calibrated) : ∃ Q, Law A L s P b F Q := by
  have pc := s.v.mp
  obtain ⟨R,l,o⟩ := Kinetic.raw_support P s.v.M L pc b
  obtain ⟨N,pn,n⟩ := Column.raw_amplitude P s.v.M L b pc
  obtain ⟨G,c,e⟩ := raw_continuous P s.v.M L b pc
  obtain ⟨X,mx,ex⟩ := joint_3d (c.comp_aestronglyMeasurable (cells_meas mf h))
  let Q (i : Fin 6) (z : Spacetime) := (closedBall (0:Space) R).indicator
    (fun p => max (-N) (min N (X z (i,p))))
  refine ⟨Q,fun i => ?_,⟨N,pn,?_⟩,⟨R,l,fun i z p a => indicator_of_notMem a _⟩,h.mono (fun _ a => a.stopped),?_⟩
  · have m : Measurable (fun z : (Spacetime) × Space => X z.1 (i,z.2)) :=
      mx.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    exact (measurable_const.max (measurable_const.min m)).indicator
      (measurableSet_closedBall.preimage measurable_snd)
  · intro i z p
    unfold Q
    by_cases a : p ∈ closedBall (0:Space) R
    · rw [indicator_of_mem a,Real.norm_eq_abs,abs_le]
      exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
    rwa [indicator_of_notMem a,norm_zero]
  filter_upwards [h,ex] with z v j
  have a : Kinetic.Packed P s.v.M L (cellsOf L F z) :=
    ⟨pc,v.stopped.box,v.stopped.fuel,v.stopped.support⟩
  intro i
  filter_upwards [species_ae (j.symm.trans (e _ a)) i,
    species_ae (o _ a) i, species_ae (n _ a) i] with p y o k
  unfold Q
  by_cases h : p ∈ closedBall (0:Space) R
  · rw [indicator_of_mem h,y]
    rw [Real.norm_eq_abs,abs_le] at k
    rw [min_eq_right k.2,max_eq_right k.1]
  exact (indicator_of_notMem h _).trans (o h).symm

variable {Q : Fin 6 → Spacetime → Space → ℝ}

theorem Law.packed (h : Law A L s P b F Q) :
    ∀ᵐ z ∂volume.restrict (Pulse.slab A), Kinetic.Packed P s.v.M L (cellsOf L F z) :=
  h.stop.mono fun _ a => ⟨s.v.mp,a.box,a.fuel,a.support⟩

def moved (c : Space) (F : Fin 6 → Spacetime → Space → ℝ) (i : Fin 6) (z : Spacetime) :=
  F i (move c z)

theorem Law.translated (h : Law A L s P b F Q) (c : Space) :
    Law A L s P b (moved c F) (moved c Q) := by
  have p : MeasurePreserving (move c) volume volume :=
    measurePreserving_add_right volume (offset c)
  have j : MapsTo (move c) (Pulse.slab A) (Pulse.slab A) := by
    intro z l
    simpa [Pulse.slab,move,offset] using l
  have u := p.quasiMeasurePreserving.restrict j
  obtain ⟨B,d,w⟩ := h.bound
  obtain ⟨R,l,m⟩ := h.support
  exact ⟨fun i => (h.meas i).comp ((p.measurable.comp measurable_fst).prodMk measurable_snd),
    ⟨B,d,fun i z => w i (move c z)⟩,⟨R,l,fun i z => m i (move c z)⟩,
    u.ae h.stop,u.ae h.eq⟩

theorem slab_iterated {p : Spacetime → Prop} (h : ∀ᵐ z ∂volume.restrict (Pulse.slab A), p z) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 A), ∀ᵐ x : Space, p (WithLp.toLp 2 (t,x)) := by
  have k : MeasurableSet (Pulse.slab A) :=
    measurableSet_Ioo.preimage (WithLp.continuous_fst 2 ℝ Space).measurable
  have a := (WithLp.volume_preserving_toLp ℝ Space).quasiMeasurePreserving.ae
    ((ae_restrict_iff' k).mp h)
  rw [Measure.volume_eq_prod] at a
  have v : ∀ᵐ t ∂volume, t ≠ A := by simp [ae_iff]
  filter_upwards [ae_restrict_of_ae (Measure.ae_ae_of_ae_prod a),
    ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae v] with t b m e
  exact b.mono fun _ j => j ⟨m.1,lt_of_le_of_ne m.2 e⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy
