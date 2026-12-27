/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpeciesJoint
public import PlasmaLean.Design.CircularMovingGraphRelSpeciesCurrent

/-! # Finite propagation of particle and current densities -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Flight.Species
open Fields Set MeasureTheory Filter Topology
open scoped ENNReal

variable (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) (E B : Field)
  (p : ℝ≥0∞) [Fact (1 ≤ p)] {s t : ℝ}

theorem transport_causal {D H : Field} (e : EqOn E.val D.val (uIcc s t))
    (b : EqOn B.val H.val (uIcc s t)) :
    transport m q pm E B p s t = transport m q pm D H p s t := by
  have eq (i : Fin 6) : (lorentz (q i) E B (pm i)).run t s =
      (lorentz (q i) D H (pm i)).run t s := by
    apply funext
    apply Driver.causal
    rw [uIcc_comm]
    intro r hr
    change force (m i) (q i) E B r = force (m i) (q i) D H r
    ext1 x
    simp only [force,e hr,b hr]
  have u : run m q pm E B t s = run m q pm D H t s := by
    funext z
    simp only [run,eq]
  unfold transport
  congr 1

theorem transport_ball {a : Space} {R T : ℝ} (h : |t-s| ≤ T) (f : Lp ℝ p ν)
    (off : ∀ᵐ z ∂ν, z.1 ∉ Metric.closedBall a R → f z = 0) :
    ∀ᵐ z ∂ν, z.1 ∉ Metric.closedBall a (R+T) → transport m q pm E B p s t f z = 0 := by
  filter_upwards [transport_ae m q pm E B p s t f,
    (preserves m q pm E B t s).quasiMeasurePreserving.ae off] with z u v nz
  rw [u,Function.comp_apply]
  apply v
  intro y
  apply nz
  refine Metric.mem_closedBall.mpr ((dist_triangle _ (run m q pm E B t s z).1 _).trans ?_)
  rw [add_comm R T]
  refine add_le_add (le_trans ?_ h) (Metric.mem_closedBall.mp y)
  rw [dist_comm,dist_eq_norm,abs_sub_comm]
  exact light (q z.2.1) E B (pm z.2.1) t s (z.1,z.2.2)

theorem current_ball {a : Space} {R T : ℝ} (h : |t-s| ≤ T) (f : Total)
    (off : ∀ᵐ z ∂ν, z.1 ∉ Metric.closedBall a R → f z = 0) :
    ∀ᵐ x, x ∉ Metric.closedBall a (R+T) →
      current m q pm (transport m q pm E B 1 s t f) x = 0 :=
  current_support m q pm _ (transport_ball m q pm E B 1 h f off)

theorem current_size (s t : ℝ) (f : Total) :
    ‖current m q pm (transport m q pm E B 1 s t f)‖ ≤ ‖q‖ * ‖f‖ := by
  simpa using (current m q pm).le_of_opNorm_le (current_norm m q pm)
    (transport m q pm E B 1 s t f)
