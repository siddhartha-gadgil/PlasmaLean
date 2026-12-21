/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSlitControl


/-! # Extending a state estimate from one fundamental cell -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Real

open Metric Filter

open Set

theorem cell_extend {s : ℝ} {g : Labels} (sm : g.Smooth s) {P : Angles → State5 → Prop}
    (period : ∀ (x y : ℂ) (v : State5), (P (x+2*π,y) (v+Setup.turn) ↔ P (x,y) v) ∧
      (P (x,y+2*π) v ↔ P (x,y) v)) {r : ℝ} (_small : r ≤ s)
    (cell : ∀ z ∈ strip r, (z.1.re,z.2.re) ∈ Icc (0:ℝ) (2*π) ×ˢ Icc (0:ℝ) (2*π) →
      ∀ v, dist v (g.state z) ≤ r → P z v) :
    ∀ z ∈ strip r, ∀ v, dist v (g.state z) ≤ r → P z v := by
  rintro ⟨x,y⟩ ⟨hx,hy⟩ v hv
  let d := v - g.state (x,y)
  have hd : ‖d‖ ≤ r := by rwa [dist_eq_norm] at hv
  let Q := fun z => P z (d + g.state z)
  have qa (b : ℂ) : Function.Periodic (fun a => Q (a,b)) (2*(π:ℂ)) := by
    intro a
    apply propext
    dsimp only [Q]
    rw [(sm.periods a b).1,← add_assoc]
    exact (period a b _).1
  have qu (a : ℂ) : Function.Periodic (fun b => Q (a,b)) (2*(π:ℂ)) := by
    intro b
    apply propext
    dsimp only [Q]
    rw [(sm.periods a b).2]
    exact (period a b _).2
  have reduce (z : ℂ) (hz : |z.im| < r) :
      ∃ n : ℤ, (z-n • (2*(π:ℂ))).re ∈ Icc 0 (2*π) ∧ |(z-n • (2*(π:ℂ))).im| < r := by
    obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos z.re 0
    refine ⟨n,?_,?_⟩
    · simpa [zsmul_eq_mul] using Ico_subset_Icc_self hn
    · simpa [zsmul_eq_mul] using hz
  obtain ⟨m,a,ax⟩ := reduce x hx
  obtain ⟨n,b,by'⟩ := reduce y hy
  suffices Q (x,y) by simpa [Q,d] using this
  rw [← (show Q (x-m • (2*(π:ℂ)),y) = Q (x,y) from ((qa y).zsmul m).sub_eq x),
    ← (show Q (x-m • (2*(π:ℂ)),y-n • (2*(π:ℂ))) = _ from ((qu _).zsmul n).sub_eq y)]
  apply cell _ ⟨ax,by'⟩ ⟨a,b⟩
  simpa [dist_eq_norm] using hd

end PlasmaLean.Circular.CoilControl.Newton
