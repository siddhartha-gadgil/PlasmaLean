/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedLaunch

/-! # Embedding the matched packet into the six-species velocity space -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Kernel

variable {a : Preparation} {c N : ℝ} (z : Zone a c N)
variable {q l P Rₘ C : ℝ} {J : Space} {S : Space →ₗ[ℝ] Space} {f : Densities}

abbrev PhasePoint := Flight.Species.Momentum

namespace Densities

def Good (f : Densities) (Rₘ C : ℝ) :=
  0 ≤ C ∧ Envelope Rₘ C f.D ∧ Envelope Rₘ C f.T ∧ Envelope Rₘ C f.E

theorem Good.all (b : f.Good Rₘ C) (i : Fin 6) :
    Envelope Rₘ C (fun u => f.val (i,u)) := by
  obtain ⟨h,d,t,e⟩ := b
  have z : Envelope Rₘ C 0 :=
    ⟨continuous_const,by simp,fun _ => ⟨le_rfl,h⟩⟩
  fin_cases i
  · exact d
  · exact t
  · exact e
  all_goals exact z

theorem Good.continuous (b : f.Good Rₘ C) : Continuous f.val := by
  rw [continuous_iff_continuousAt]
  intro y
  have c : Continuous (fun z : PhasePoint => f.val (y.1,z.2)) :=
    (b.all y.1).continuous.comp continuous_snd
  exact c.continuousAt.congr ((continuous_fst.continuousAt.eventually
    (isOpen_discrete {_} |>.mem_nhds rfl)).mono fun z e => by
      change f.val (y.1,z.2) = f.val (z.1,z.2)
      rw [show z.1 = y.1 from e])

theorem Good.compact (b : f.Good Rₘ C) : HasCompactSupport f.val := by
  refine HasCompactSupport.intro (isCompact_univ.prod (isCompact_closedBall 0 Rₘ)) ?_
  intro y h
  exact by_contra fun e => h ⟨mem_univ _,(b.all y.1).support (subset_tsupport _ e)⟩

theorem Good.range (b : f.Good Rₘ C) (y : PhasePoint) :
    f.val y ∈ Icc 0 C := (b.all y.1).value _

theorem Good.neutral (b : f.Good Rₘ C) (a : Mixture)
    (h : Exact a q N P J S f) :
    (∫ y, f.val y * charges q y.1 ∂Flight.Species.μ) = 0 := by
  have c : Continuous (fun y : PhasePoint => f.val y * charges q y.1) :=
    b.continuous.mul ((continuous_of_discreteTopology : Continuous (charges q)).comp continuous_fst)
  have k : HasCompactSupport (fun y : PhasePoint => f.val y * charges q y.1) := b.compact.mul_right
  rw [integral_prod _ (c.integrable_of_hasCompactSupport k),integral_count]
  simp only [Fin.sum_univ_succ,val,charges]
  simpa [mul_comm,add_assoc] using h.neutral

end Densities

theorem Mixture.Physical.good {a : Mixture} (hl : 0 < l) (hp : 0 ≤ P) (hc : 0 ≤ C)
    (h : a.Physical q l P Rₘ C J S) :
    (a.profile q l P J S).Good (l*Rₘ) (C * (P/l^5)) :=
  ⟨by positivity,h.D,h.T,h.E⟩

def Mixture.Physical.seed {a : Mixture} (hl : 0 < l) (hp : 0 ≤ P) (hc : 0 ≤ C)
    (h : a.Physical q l P Rₘ C J S) : Flight.Species.Seed (charges q) :=
  let b := h.good hl hp hc
  ⟨(a.profile q l P J S).val,b.continuous,b.compact,
    fun y => (b.range y).1,b.neutral a h.moments⟩

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
