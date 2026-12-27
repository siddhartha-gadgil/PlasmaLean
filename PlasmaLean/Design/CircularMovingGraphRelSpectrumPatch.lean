/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpectrumStopped
public import PlasmaLean.Design.CircularMovingGraphRelCapFamily

/-! # Velocity moments on translated patches -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open Average (Spacetime BoundedBox Channel)

theorem patch {T : ℝ} {K : Set Spacetime} (ck : IsCompact K) (sub : K ⊆ slab T) :
    ∃ (χ : Spacetime → ℂ) (r : ℝ), ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ slab T ∧ (∀ x ∈ K, χ x = 1) ∧ 0 ≤ r ∧
      ∀ x ∈ tsupport χ, x.snd ∈ ball (0:Space) r := by
  have op : IsOpen (slab T) := isOpen_Ioo.preimage (WithLp.continuous_fst _ _ _)
  obtain ⟨L,c,g,l⟩ := exists_compact_between ck op sub
  obtain ⟨b,d,_,s,w⟩ := exists_contDiff_support_eq_eq_one_iff (n:=⊤) isOpen_interior ck.isClosed g
  let χ := Complex.ofRealCLM ∘ b
  have t : tsupport χ ⊆ L := by
    apply (tsupport_comp_subset (map_zero Complex.ofRealCLM) b).trans
    rw [tsupport,s]
    exact closure_minimal interior_subset c.isClosed
  obtain ⟨A,a⟩ := c.exists_bound_of_continuousOn (WithLp.continuous_snd 2 ℝ Space).continuousOn
  refine ⟨χ,|A|+1,Complex.ofRealCLM.contDiff.comp d,
    c.of_isClosed_subset (isClosed_tsupport _) t,t.trans l,?_,by positivity,?_⟩
  · intro x hx
    simp [χ,(w x).mp hx]
  intro x hx
  rw [mem_ball_zero_iff]
  exact lt_of_le_of_lt ((a x (t hx)).trans (le_abs_self _)) (lt_add_one _)

def offset (c : Space) : Spacetime := WithLp.toLp 2 (0,c)
def move (c : Space) (x : Spacetime) := x + offset c
def shift (c : Space) (χ : Spacetime → ℂ) (x : Spacetime) := χ (x-offset c)

theorem shift_smooth (c : Space) {χ : Spacetime → ℂ} (d : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (shift c χ) := d.comp (contDiff_id.sub contDiff_const)

theorem shift_compact (c : Space) {χ : Spacetime → ℂ} (d : HasCompactSupport χ) :
    HasCompactSupport (shift c χ) := d.comp_homeomorph (Homeomorph.addRight (offset c)).symm

theorem shift_sub (c : Space) {χ : Spacetime → ℂ} {T : ℝ} (s : tsupport χ ⊆ slab T) :
    tsupport (shift c χ) ⊆ slab T := by
  intro x hx
  have l := s (show x - offset c ∈ tsupport χ from
    tsupport_comp_subset_preimage χ (continuous_id.sub continuous_const) hx)
  simpa [slab,offset] using l

theorem shift_loc (c : Space) {χ : Spacetime → ℂ} {r : ℝ}
    (s : ∀ x ∈ tsupport χ, x.snd ∈ ball (0:Space) r) :
    ∀ x ∈ tsupport (shift c χ), x.snd ∈ ball c r := by
  intro x hx
  have l := s (x-offset c) (tsupport_comp_subset_preimage χ
    (continuous_id.sub continuous_const) hx)
  simpa [mem_ball,dist_eq_norm,offset] using l

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
