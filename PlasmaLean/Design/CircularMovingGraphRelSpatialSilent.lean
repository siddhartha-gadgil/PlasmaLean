/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialQuietTrace

/-! # Zero transport rates and the normal electric diagnostic -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace

namespace Cuts

/-- Observable vanishing for every interval, with the same representative
giving the rates almost everywhere. -/
def Silent (p : PulseRate 10) : Prop :=
  (∀ a ∈ I, ∀ b ∈ I, between p a b = 0) ∧ ∀ᵐ t ∂volume.restrict I, p.rate t = 0

theorem Trace.silent {D : Set Space} {J : ℝ → Space → Space}
    {p : PulseRate 10} (tr : Trace D J p) (d : Regular D)
    (off : ∀ t ∈ I, ∀ᵐ x ∂volume.restrict D, J t x = 0) : Silent p := by
  have z (t : ℝ) (ht : t ∈ I) : p.total t = 0 :=
    tr.no_outflow d off (show (0:ℝ) ∈ I by norm_num [I]) ht
  refine ⟨fun a ha b hb => by rw [between,z a ha,z b hb,sub_zero],?_⟩
  have hi := p.intervalIntegrable_prefix (show (10:ℝ) ∈ I by norm_num [I])
  rw [show I = Icc (0:ℝ) 10 from rfl,← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae hi.ae_hasDerivAt_integral] with t ht k
  have der : HasDerivAt p.total (p.rate t) t :=
    k (by rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 10)]; exact Ioo_subset_Icc_self ht)
      0 left_mem_uIcc
  have e : p.total =ᶠ[𝓝 t] fun _ => (0:ℝ) :=
    Eventually.mono (Icc_mem_nhds ht.1 ht.2) fun u hu => z u hu
  exact der.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq e)

/-- Every normal probe of a vanished field is zero. -/
theorem Observation.Normal.zero {Z : Type*} {U : ℝ → Set Space} {W : Set Space}
    {ε u t e : ℝ} {o : Observation U W 10 ε Z} {r : Z}
    (m : o.Normal r u t e) (d : Regular (U u)) (off : EqOn (o.field r t) 0 (U u)) :
    e = 0 := by
  obtain ⟨_,a,C,q,k⟩ := m
  have h (j : ℕ) : testFlux (a j) (o.field r) t = 0 := by
    have b : ∀ᵐ z ∂volume.restrict (U u), ‖o.field r t z‖ ≤ 0 :=
      (ae_restrict_mem d.op.measurableSet).mono fun z hz => by simp [off hz]
    simpa using flux_bound d b (q.smooth j) (q.supported j)
  exact tendsto_nhds_unique k (by simp [h])

end Cuts

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
