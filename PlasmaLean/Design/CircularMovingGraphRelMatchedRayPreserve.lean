/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRayDeposit

/-! # Preservation of the full first moment by relocation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Ray
open Vacuum QSRank


variable {ψ φ : Space → ℝ} {f g : Space → Space}

theorem deposit_force (a : Anchor ψ) (h : Load f) :
    ∫ b, deposit ψ f b = ∫ y, f y := by
  unfold deposit
  rw [integral_integral_swap (move_local a h).product]
  simp only [move,integral_smul_const,integral_neg,scalar_integral a,neg_neg,one_smul]

theorem Localized.pairing {G : Space → Space → Space} (d : Localized G) (v : Space) :
    Localized (fun b y => ⟪v,G b y⟫ • b) := by
  obtain ⟨L,c,off⟩ := d.ends
  obtain ⟨K,k,start⟩ := d.starts
  refine ⟨(contDiff_const.inner ℝ d.smooth).smul contDiff_fst,⟨L,c,?_⟩,⟨K,k,?_⟩⟩
  · intro b y hy
    simp [off b y hy]
  · intro b y hb
    simp [start b y hb]

theorem deposit_moment (a : Anchor ψ) (h : Load f) (v : Space) :
    moment (deposit ψ f) v = moment f v := by
  have d := move_local a h
  have e (b : Space) : ⟪deposit ψ f b,v⟫ • b = ∫ y, ⟪v,move ψ f b y⟫ • b := by
    rw [deposit,real_inner_comm,integral_smul_const,integral_inner (d.column b)]
  have c (y : Space) : (∫ b, ⟪v,move ψ f b y⟫ • b) = ⟪f y,v⟫ • y := by
    have k (b : Space) : ⟪v,move ψ f b y⟫ • b = ⟪f y,v⟫ • ((-scalar ψ y b) • b) := by
      rw [move,real_inner_smul_right,smul_smul,real_inner_comm v,mul_comm]
    simp_rw [k]
    rw [integral_smul,scalar_moment a]
  unfold moment
  simp_rw [e]
  rw [integral_integral_swap (d.pairing v).product]
  simp_rw [c]

theorem deposit_add (a : Anchor ψ) (h : Load f) (k : Load g) (b : Space) :
    deposit ψ (fun y => f y + g y) b = deposit ψ f b + deposit ψ g b := by
  have e (y : Space) : move ψ (fun t => f t + g t) b y =
      move ψ f b y + move ψ g b y := by simp [move,smul_add]
  unfold deposit
  simp_rw [e]
  exact integral_add ((move_local a h).column b) ((move_local a k).column b)

theorem deposit_balanced (a : Anchor ψ) (h : Balanced f) : Balanced (deposit ψ f) := by
  have d := deposit_load a h.load
  refine ⟨d.smooth,d.compact,(deposit_force a h.load).trans h.force,?_⟩
  intro v w
  rw [deposit_moment a h.load,deposit_moment a h.load,h.torque]

theorem balanced_difference (h : Load f) (k : Load g)
    (e : (∫ y, f y) = ∫ y, g y) (m : ∀ v, moment f v = moment g v) :
    Balanced (fun y => f y - g y) := by
  have d := h.sub k
  refine ⟨d.smooth,d.compact,?_,?_⟩
  · rw [integral_sub h.integrable k.integrable,e,sub_self]
  · intro v w
    simp only [h.moment_sub k,m,sub_self,inner_zero_left,inner_zero_right]

theorem balance (a : Anchor ψ) (h : Load f) :
    Balanced (fun y => f y - deposit ψ f y) :=
  balanced_difference h (deposit_load a h) (deposit_force a h).symm
    fun v => (deposit_moment a h v).symm

theorem relocate (a : Anchor ψ) (b : Anchor φ) (h : Load f) :
    Balanced (fun y => deposit ψ f y - deposit φ f y) :=
  balanced_difference (deposit_load a h) (deposit_load b h)
    ((deposit_force a h).trans (deposit_force b h).symm)
    fun v => (deposit_moment a h v).trans (deposit_moment b h v).symm

end Ray

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
