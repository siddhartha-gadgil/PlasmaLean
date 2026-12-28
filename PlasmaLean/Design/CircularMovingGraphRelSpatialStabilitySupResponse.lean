/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupCutoff

/-! # Signed response data for the self-consistent interior Maxwell problem -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Mild.Pulse Pulse.Retarded MaxwellGroup.Kirchhoff
open Average (V V_smooth)

namespace Stability

namespace Supremum


variable {x₀ : Total} {T ρ P M N R J δ l B : ℝ}
    {G : ℝ → Cell → Cell} {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i}
    {D H : Flight.Field} {a : Mild.Source q T ρ M N P G}
    {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {χ : Pulse.Weight} {Y : Pulse.Exterior.Profile} {V₀ : ℝ → Cell}
    {b : Space} {t : ℝ} {f g : ℝ → Total}

variable {A L I E K W U C : ℝ}

variable {F : Symbol} {c : Retarded.Profile} {κ : Space → ℝ}

variable {k : MaxwellGroup.Kernel} {p : 0 ≤ T}
    {u₀ : MaxwellGroup.State} {u : MaxwellGroup.History T}

open Rel.Kernel.Local.Reaction (allSlots)

variable {x : Total} {s S X : ℝ}


theorem Cutoff.add {y : Total} (i : Cutoff L x) (j : Cutoff L y) : Cutoff L (x+y) := by
  filter_upwards [i,j,Lp.coeFn_add x y] with z a b e o
  rw [e,Pi.add_apply,a o,b o,add_zero]

theorem Cutoff.smul (i : Cutoff L x) (v : ℝ) : Cutoff L (v • x) := by
  filter_upwards [i,Lp.coeFn_smul v x] with z a e o
  rw [e,Pi.smul_apply,a o,smul_zero]

/-- Quantities fixed before selecting a comparison cone. -/
structure Background (a : Mild.Source q T ρ M N P G)
    (h : ∀ i, Measurable (rate i)) (m : Fin 6 → ℝ) (pm : ∀ i, 0 < m i)
    (k : MaxwellGroup.Kernel) (p : 0 ≤ T) (D : Flight.Field) (δ R : ℝ)
    (x₀ : Total) (u₀ : MaxwellGroup.State) (u : MaxwellGroup.History T) (f : ℝ → Total)
    (A C L S X : ℝ) : Prop where
  pulse : Mild.Pulse a h m pm k p D δ R x₀ u₀ u f
  step : 0 < δ
  cap : P ≤ L
  room : PhaseRoom A C L f
  start : 0 ≤ A
  horizon : A ≤ T
  stop : A ≤ S
  fixed : ∃ H, (∀ s x, ‖D.val s x‖ ≤ H) ∧ ∀ s ∈ Icc 0 A, Retarded.size k p u H s ≤ X

theorem Window.relative (w : Window b J Y χ)
    (z : Sensitivity G ρ C L Y q K W) (d : Benchmark G ρ A C L Y V₀)
    (r : Background a h m pm k p D δ R x₀ u₀ u f A C L S X)
    (j : ZoneClose (ball b J) I (f 0) (V₀ 0)) (e : FieldBound b J A l E (Species.E k p u))
    (pi : 0 ≤ I) (pe : 0 ≤ E) (pl : K+W < l) :
    let y := fun s => f s-w.test.density s
    let v := (Pulse.stream_test m q (Species.E k p u) (Species.B k p D u)
      w.smooth w.compact pm).density
    let g := Pulse.residual a h δ f w.test.density v
    Relative m q pm h L S X (K+W) k p u D δ y g b J A l I (I+E) := by
  intro y v g
  have c := z.kinetic d r.room r.pulse.evolution.equation r.start r.horizon r.step j e pi pe pl
  have o : 0 ≤ K+W := add_nonneg z.nonneg z.pos
  have l₀ := o.trans_lt pl
  refine ⟨w.signed r.pulse,r.step,r.horizon,r.stop,l₀,r.fixed,⟨pi,add_nonneg pi pe,o⟩,
    ?_,?_,?_,(w.tracks_iff d).mp c,?_⟩
  · exact fun s hs => Cutoff.sub (r.room.cap s hs) (w.off d hs)
  · intro s hs
    have t := Ioo_subset_Icc_self hs
    have i : Cutoff L (f s) := r.room.cap s t
    have q₀ : Cutoff L (a.spatial s (f s)) :=
      RelFiber.lift_momentum a.joint a.lip a.zero a.reach s
        (Icc_subset_Icc_right r.horizon t) _ r.cap _ i
    exact ((q₀.sub (i.smul ρ)).add ((w.off d t).generator h δ)).sub
      (w.stream_off d m q pm (Species.E k p u) (Species.B k p D u) hs)
  · exact (w.close_iff (d.agrees 0 ⟨le_rfl,r.start⟩) measurableSet_ball (Subset.refl _)).mp j
  intro t ht
  have cost := z.local_cost d r.room w m pm (Species.B k p D u) a h δ (add_nonneg pi pe) c e t ht
  refine cost.mono (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  linarith only [mul_nonneg z.pos pi]

end Supremum

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
