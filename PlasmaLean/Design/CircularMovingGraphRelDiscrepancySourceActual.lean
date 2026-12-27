/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancySourceLaw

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


variable {Q : Fin 6 → Spacetime → Space → ℝ}
    (a : Mild.Source q T (P.loss + Sensors.shift P) M N W
      (Mild.combined P (s.theta b) (s.gain b P)))

def signed (t : ℝ) : Total := a.spatial t (f t) - (P.loss + Sensors.shift P) • f t

theorem Law.represents (h : Law A L s P b F Q)
    (rep : ∀ i, Represents A i f (Function.uncurry (F i)))
    (box : ∀ t ∈ Icc 0 A, Box s.v.M (f t))
    (fuel : ∀ t ∈ Icc 0 A, Capped fuels P.A (f t))
    (cap : ∀ t ∈ Icc 0 A, ∀ᵐ y ∂Species.ν, y.2.2 ∉ closedBall 0 L → f t y = 0)
    (fast : s.w.χ = Window.alphaGate) (plateau : ∀ p ∈ closedBall (0:Space) L, s.v.χ p = 1)
    (i : Fin 6) :
    Represents A i (signed (f:=f) a) (Function.uncurry (Q i)) := by
  filter_upwards [slab_iterated h.stop,slab_iterated h.eq,pulse_cell rep cap,
    ae_restrict_mem measurableSet_Ioc] with t j k l ht
  have d := Ioc_subset_Icc_self ht
  filter_upwards [j,k,l,spatial_law a t (box t d) (fuel t d)] with x g u y v
  let z := WithLp.toLp 2 (t,x)
  have m : ∀ᵐ w ∂Species.μ, s.v.χ w.2 * cellsOf L F z w = cellsOf L F z w := by
    filter_upwards [g.support] with w e
    by_cases q : w.2 ∈ closedBall (0:Space) L
    · rw [plateau _ q,one_mul]
    simp [show cellsOf L F z w = 0 from e q]
  have eq := s.raw_eq b P g.box g.fuel fast m
  rw [← y] at v
  filter_upwards [u i,species_ae eq i,species_ae v i] with p z₁ z₂ z₃
  exact z₁.trans (z₂.symm.trans z₃.symm)

theorem translated_rep {i : Fin 6} (c : Space) (rep : Represents A i f (Function.uncurry (Q i))) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 A), ∀ᵐ x : Space, ∀ᵐ p,
      moved c Q i (WithLp.toLp 2 (t,x)) p = f t (x+c,i,p) := by
  filter_upwards [rep] with t j
  filter_upwards [(measurePreserving_add_right volume c).quasiMeasurePreserving.ae j] with x e
  have m : move c (WithLp.toLp 2 (t,x)) = WithLp.toLp 2 (t,x+c) := by
    rw [move,offset,← WithLp.toLp_add]
    simp
  unfold moved
  rw [m]
  exact e

theorem actual (mf : ∀ i, Measurable (Function.uncurry (F i)))
    (rep : ∀ i, Represents A i f (Function.uncurry (F i)))
    (box : ∀ t ∈ Icc 0 A, Box s.v.M (f t))
    (fuel : ∀ t ∈ Icc 0 A, Capped fuels P.A (f t))
    (cap : ∀ t ∈ Icc 0 A, ∀ᵐ y ∂Species.ν, y.2.2 ∉ closedBall 0 L → f t y = 0)
    (fast : s.w.χ = Window.alphaGate) (plateau : ∀ p ∈ closedBall (0:Space) L, s.v.χ p = 1) :
    ∃ Q, Law A L s P b F Q ∧ ∀ i, Represents A i (signed (f:=f) a) (Function.uncurry (Q i)) := by
  obtain ⟨Q,h⟩ := law_exists mf (on_ball (L:=L) mf rep box fuel) b
  exact ⟨Q,h,h.represents a rep box fuel cap fast plateau⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy
