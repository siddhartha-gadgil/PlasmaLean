/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialObstructionGraph
public import PlasmaLean.Design.CircularMovingGraphWaveZoneCover

/-! # Removing null sheets from square-integrable Maxwell curls -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate
open Kirchhoff Metric

namespace Obstruction

open WaveZone

variable {u v : State}

theorem local_zero (d : Graph u v) {x : Space} {R : ℝ} (p : 0 < R)
    (st : Stationary u x R) :
    ∀ᵐ y ∂volume.restrict (ball x (R/2)), v y = 0 := by
  let A := localization x (R/2)
  have pt := half_pos p
  have h : HasDerivAt (fun t => A (free t u)) (A v) 0 := by
    have j := A.hasFDerivAt.comp_hasDerivAt 0 (d.derivative 0)
    rw [free_zero] at j
    exact j
  have z : HasDerivWithinAt (fun t => A (free t u)) 0 (Icc 0 (R/2)) 0 := by
    refine ((hasDerivAt_const (0:ℝ) (A u)).hasDerivWithinAt).congr ?_ (by rw [free_zero])
    intro t ht
    have e := st.free_eq (r:=R) le_rfl ht.1
    rw [← sub_eq_zero,← map_sub] at e ⊢
    exact restrict_zero (show R/2 ≤ R-t by linarith [ht.2]) e
  have ud := uniqueDiffOn_Icc pt _ (left_mem_Icc.mpr pt.le)
  have k : localize x (R/2) v = 0 :=
    (h.hasDerivWithinAt.derivWithin ud).symm.trans (z.derivWithin ud)
  have f := localized x (R/2) v
  rw [k] at f
  apply (ae_restrict_iff' measurableSet_ball).mpr
  filter_upwards [f,Lp.coeFn_zero Fiber 2 (volume : Measure Space)] with y hy h0 mem
  rw [h0,Pi.zero_apply,indicator_of_mem mem] at hy
  exact hy.symm

/-- A finite-energy curl cannot be supported solely on a null sheet.
The local test uses one-sided finite propagation of the free group. -/
theorem stationary_graph (d : Graph u v) {D : Set Space}
    (op : IsOpen D) (ne : ∀ᵐ x, x ∈ D)
    (st : ∀ x r, closedBall x r ⊆ D → Stationary u x r) : Graph u 0 := by
  have a : ∀ᵐ x, x ∈ D → v x = 0 := by
    apply ae_local
    intro x hx
    obtain ⟨r,p,i⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (op.mem_nhds hx)
    exact ⟨r/2,half_pos p,local_zero d p (st x r i)⟩
  have e : v = 0 := by
    apply Lp.ext
    filter_upwards [a,ne,Lp.coeFn_zero Fiber 2 (volume : Measure Space)] with x f m z
    exact (f m).trans z.symm
  exact e ▸ d

end Obstruction
end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
