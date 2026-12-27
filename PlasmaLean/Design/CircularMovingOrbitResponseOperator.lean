/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingOrbitSolve

/-! # Simultaneous regular response to a Banach space of incident data -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist

open Set Filter Topology Metric
open scoped ContDiff

variable {E F G X Y Z : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup G] [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

namespace Presented


/-- A single deformation neighborhood works for the entire incident space.
The solution operator is differentiable in operator norm. -/
theorem response_operator [CompleteSpace X] [CompleteSpace Y] [CompleteSpace F]
    [CompleteSpace G] (I : X →L[ℝ] E) (J : Y →L[ℝ] F) (inj : Function.Injective J)
    (M : E →L[ℝ] F →L[ℝ] F) (B : E →L[ℝ] G →L[ℝ] F)
    (stable : ∀ x y, ∃ z, J z = M (I x) (J y))
    (load : ∀ x w, ∃ z, J z = B (I x) w)
    (A : Z → X) (s : ContDiffAt ℝ 1 A 0) (az : A 0 = 0) :
    ∃ v : Z → G →L[ℝ] Y, ContDiffAt ℝ 1 v 0 ∧ v 0 = 0 ∧
      ∀ᶠ p in 𝓝 (0:Z), ∀ w u, u = B (I (A p)) w + M (I (A p)) u ↔ u = J (v p w) := by
  obtain ⟨L,h⟩ := action I J inj M stable
  obtain ⟨b,hb⟩ := bilinear J inj (B.comp I) load
  let R := fun z => ContinuousLinearMap.id ℝ Y - L (A z)
  let S := fun z => ContinuousLinearMap.id ℝ F - M (I (A z))
  have c : ContDiffAt ℝ 1 R 0 := contDiffAt_const.sub (L.contDiff.contDiffAt.comp _ s)
  have d : ContDiffAt ℝ 1 S 0 := contDiffAt_const.sub ((M.comp I).contDiff.contDiffAt.comp _ s)
  have i : (R 0).IsInvertible := by
    simp only [R,az,map_zero,sub_zero]
    exact ⟨ContinuousLinearEquiv.refl ℝ Y,rfl⟩
  have j : (S 0).IsInvertible := by
    simp only [S,az,map_zero,sub_zero]
    exact ⟨ContinuousLinearEquiv.refl ℝ F,rfl⟩
  have ci := (i.contDiffAt_map_inverse (n := 1)).comp (f := R)
    (g := fun T : Y →L[ℝ] Y => T.inverse) 0 c
  refine ⟨fun p => (R p).inverse.comp (b (A p)),
    ci.clm_comp (b.contDiff.contDiffAt.comp _ s),by simp [az],?_⟩
  filter_upwards [c.continuousAt.eventually i.eventually_nhds,
    d.continuousAt.eventually j.eventually_nhds] with p ip jp w u
  have comm (y : Y) : S p (J y) = J (R p y) := by
    simp only [R,S,sub_apply,ContinuousLinearMap.id_apply,map_sub,h]
  rw [← sub_eq_iff_eq_add]
  change S p u = B (I (A p)) w ↔ u = J ((R p).inverse (b (A p) w))
  have eq : S p (J ((R p).inverse (b (A p) w))) = B (I (A p)) w := by
    rw [comm,ip.self_apply_inverse]
    exact hb _ _
  exact ⟨fun e => jp.injective (e.trans eq.symm),fun e => e.symm ▸ eq⟩

end Presented
end PlasmaLean.Circular.Construction.Flow.Persist
