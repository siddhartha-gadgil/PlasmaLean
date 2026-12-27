/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnDescentTests

/-! # Actual mild approximations descend along the velocity subsequence -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal
open Cone
open Kernel.Local.Reaction
namespace Column

variable {S C b L : ℝ} {g : Fin 6 → Spacetime → Space → ℝ}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ}
    {f : ℕ → ℝ → Total} {T : ℕ → ℝ}

/-- Local phase symmetry survives the simultaneous limit of jump and
smoothing approximations. Every interior time need only belong to all
sufficiently late stopped histories. -/
theorem Symmetric.of_representatives (m : ∀ i, Pulse.LimitBox C (g i))
    (w : Pulse.Throughout S L F g)
    (rep : ∀ i n, Pulse.Represents (T n) i (f n) (Function.uncurry (F i n)))
    (a : ∀ t ∈ Ioo 0 S, ∀ᶠ n in atTop, t ≤ T n ∧ Parallel (f n t) b) :
    Symmetric S b L g := by
  apply Symmetric.of_tests m w
  intro i y q v
  have e (n : ℕ) := (ae_restrict_iff' measurableSet_Ioc).mp (rep i n)
  have interior : ∀ᵐ t ∂volume.restrict (Ioc 0 S), t ∈ Ioo 0 S := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [interior,ae_restrict_of_ae (ae_all_iff.mpr e)] with t ht r
  have each (n : ℕ) : ∀ᵐ x : Space, x ∈ closedBall (0:Space) b →
      t ≤ T n ∧ Parallel (f n t) b →
      F i n (WithLp.toLp 2 (t,x+y)) =ᵐ[Average.ν L] F i n (WithLp.toLp 2 (t,x)) := by
    by_cases l : t ≤ T n ∧ Parallel (f n t) b
    · have d := r n ⟨ht.1,l.1⟩
      have u := Measure.ae_ae_of_ae_prod (l.2 y q v)
      filter_upwards [d,(measurePreserving_add_right volume y).quasiMeasurePreserving.ae d,u]
        with x hx hy j z _
      apply ae_restrict_of_ae
      filter_upwards [hx,hy,species_ae j i] with p h k o
      exact k.trans ((o z).trans h.symm)
    exact ae_of_all _ fun _ _ k => (l k).elim
  filter_upwards [ae_all_iff.mpr each] with x h j
  exact (a t ht).mono fun n l => h n j l

/-- A convergent sequence of stopping times is sufficient. -/
theorem Symmetric.of_stops (m : ∀ i, Pulse.LimitBox C (g i))
    (w : Pulse.Throughout S L F g)
    (rep : ∀ i n, Pulse.Represents (T n) i (f n) (Function.uncurry (F i n)))
    (lim : Tendsto T atTop (𝓝 S))
    (a : ∀ n, ∀ t ∈ Icc 0 (T n), Parallel (f n t) b) :
    Symmetric S b L g := by
  apply Symmetric.of_representatives m w rep
  intro t ht
  filter_upwards [lim.eventually (lt_mem_nhds ht.2)] with n p
  exact ⟨p.le,a n t ⟨ht.1.le,p.le⟩⟩

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
