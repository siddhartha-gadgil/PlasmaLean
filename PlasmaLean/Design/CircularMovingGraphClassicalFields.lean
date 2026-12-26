/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphGreenMatch
public import PlasmaLean.Design.CircularMovingGraphWeakLoads
public import PlasmaLean.Design.CircularMovingGraphZeroTwo
public import PlasmaLean.Design.CircularMovingGraphRecoverGreenTwo

/-! # Classical representatives up to each side of both interfaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
variable {B V : Space → Space} {U : Set Space}

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (D : X →ₗ[ℝ] (Space → Space)) {L : Set Space}

open PhaseData Frequency CoilControl.SmoothBoundary

open CoilControl

open Fields.QSRank AmbientShift
open scoped ShapeCoefficient

open CoilControl.Newtonian Newtonian.Smooth

def ClassicalField (U : Set Space) (v : gradientSpace U) :=
  ∃ W : Space → Space, ContDiff ℝ 2 W ∧ W =ᵐ[volume.restrict U] v.val

theorem classical_field (mu : MeasurableSet U) (v : gradientSpace U)
    (load : ∀ e : Space, ∃ b : Space → ℝ, ContDiff ℝ 4 b ∧ HasCompactSupport b ∧
      (∀ x ∈ frontier U, fieldDiv (gradient b) x = 0 ∧
        fderiv ℝ (fieldDiv (gradient b)) x = 0 ∧
        fderiv ℝ (fderiv ℝ (fieldDiv (gradient b))) x = 0) ∧
      ∀ φ : Space → ℝ, ContDiff ℝ 3 φ → HasCompactSupport φ →
      (∫ x in U, ⟪e,v.val x⟫ * fieldDiv (gradient φ) x) =
        (∫ x in U, b x * fieldDiv (gradient φ) x) -
        (∫ x in U, φ x * fieldDiv (gradient b) x)) : ClassicalField U v := by
  have coord (j : Fin 3) : ∃ W : Space → ℝ, ContDiff ℝ 2 W ∧
      W =ᵐ[volume.restrict U] fun x => v.val x j := by
    obtain ⟨b,c,k,z,e⟩ := load (EuclideanSpace.single j 1)
    have m : MemLp (U.indicator (fun x => v.val x j)) 2 volume := by
      apply (memLp_indicator_iff_restrict mu.nullMeasurableSet).mpr
      exact (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp v.val
    obtain ⟨d,kd⟩ := zero_extend_two c k z
    exact recover_green_two mu (m.locallyIntegrable (by norm_num)) (c.of_le (by norm_num)) k d kd (by simpa using e)
  choose W c e using coord
  refine ⟨fun x => WithLp.toLp 2 (fun j => W j x),(contDiff_piLp 2).mpr c,?_⟩
  filter_upwards [ae_all_iff.mpr e] with x hx
  ext j
  exact hx j

open ShapeDerivative

theorem WeakShape.classical_fields {n : ℕ} {i o : CurvedFace} {h k : Plane → ℝ}
    (w : WeakShape n i o h k) (hn : 14 ≤ n)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (ch : ContDiff ℝ 11 h) (ph : Periodic h) (ck : ContDiff ℝ 11 k) (pk : Periodic k) :
    ClassicalField _ w.innerSide ∧ ClassicalField _ w.shell ∧ ClassicalField _ w.outside := by
  obtain ⟨A,B,C,I,J,M,N,ca,cb,cc,data⟩ :=
    w.response_loads hn oi oo axis ci co nest ch ph ck pk
  have base := nest (subset_closure axis)
  refine ⟨classical_field (core_measurable i) _ ?_,
    classical_field (shell_measurable i o) _ ?_,classical_field (core_measurable o).compl _ ?_⟩
  · intro e
    obtain ⟨b,c,kb,_,g⟩ := match_load i oi axis ci ca I e isClosed_empty (empty_disjoint _)
    refine ⟨b,c,kb,fun x hx => g.flat x (frontier_core oi hx),?_⟩
    intro φ d t
    rw [(data e φ d t).1,green_core i oi axis ci (c.of_le (by norm_num)) kb d t,g.pair φ (d.of_le (by norm_num))]
  · intro e
    have sep : Disjoint (range i.toTestFace.map) (range o.toTestFace.map) := by
      apply disjoint_left.mpr
      intro x hx
      have m : x ∈ closure (core i.R i.z) := by
        rw [i.closure_core_eq oi]
        exact .inr hx
      exact pathComponentIn_subset (nest m)
    have si : IsClosed (range i.toTestFace.map) := i.emb.periodicTorus.isCompact_range_torusMap.isClosed
    have so : IsClosed (range o.toTestFace.map) := o.emb.periodicTorus.isCompact_range_torusMap.isClosed
    obtain ⟨a,c,k₁,da,g⟩ := match_load i oi axis ci cb J e so sep.symm
    obtain ⟨b,d,k₂,db,h'⟩ := match_load o oo base co cb M e si sep
    have f := g.localize (a := a+b) (by
      intro x hx
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (disjoint_left.mp db hx)] with y hy
      simp [hy])
    have j := h'.localize (a := a+b) (by
      intro x hx
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (disjoint_left.mp da hx)] with y hy
      simp [hy])
    refine ⟨a+b,c.add d,k₁.add k₂,?_,?_⟩
    · intro x hx
      exact (frontier_shell oi oo hx).elim (f.flat x) (j.flat x)
    · intro φ u t
      rw [(data e φ u t).2.1,green_shell i o oi oo ci co axis nest
        (show ContDiff ℝ 3 (a+b) from (c.add d).of_le (by norm_num)) (k₁.add k₂) u t,
        f.pair φ (u.of_le (by norm_num)),j.pair φ (u.of_le (by norm_num))]
  · intro e
    obtain ⟨b,c,kb,_,g⟩ := match_load o oo base co cc N e isClosed_empty (empty_disjoint _)
    refine ⟨b,c,kb,fun x hx => g.flat x (frontier_exterior oo hx),?_⟩
    intro φ d t
    rw [(data e φ d t).2.2,green_exterior o oo base co (c.of_le (by norm_num)) kb d t,g.pair φ (d.of_le (by norm_num))]

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
