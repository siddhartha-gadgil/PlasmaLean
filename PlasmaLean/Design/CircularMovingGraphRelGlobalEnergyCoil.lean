/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGlobalEnergyCross

/-! # Static magnetic background and global work -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.WaveZone
open Fields MeasureTheory Set Filter Topology

open Metric Real MaxwellGroup Vacuum




variable {u v w : State} {T : ℝ} {g : ℝ → State}

theorem replace_static {B : Set Space} {U V u v : State}
    (a : ∀ᵐ x, x ∉ B → U x = u x) (b : ∀ᵐ x, x ∈ B → V x = v x) :
    ‖U + V‖^2 - ‖u+V‖^2 = ‖U + v‖^2 - ‖u+v‖^2 := by
  have e : inner ℂ (U-u) V = inner ℂ (U-u) v := by
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [a,b,Lp.coeFn_sub U u] with x h j d
    by_cases hx : x ∈ B
    · rw [j hx]
    rw [d,Pi.sub_apply,h hx,sub_self,inner_zero_left,inner_zero_left]
  rw [inner_sub_left,inner_sub_left] at e
  have q := congrArg Complex.re e
  simp only [Complex.sub_re] at q
  simp only [norm_add_sq (𝕜 := ℂ)]
  change (inner ℂ U V).re - (inner ℂ u V).re = _ at q
  simp only [RCLike.re_to_complex]
  linarith

theorem coil_work {A Ω : Set Space} {H : Space → Space} {V : State}
    (cp : IsCompact A) (op : IsOpen Ω) (clear : cthickening T A ⊆ Ω)
    (c : ContDiffOn ℝ 1 H Ω) (z : ∀ x ∈ Ω, fieldCurl H x = 0)
    (v : ∀ᵐ x, V x = magnetic (H x))
    (st : ∀ a r, Disjoint (closedBall a r) A → Stationary u a r)
    (um : ∀ᵐ x, ∃ b, u x = magnetic b)
    (src : ∀ᵐ s ∂volume.restrict (Ioc 0 T), ∀ᵐ x, x ∉ cthickening s A → g s x = 0)
    (el : ∀ᵐ s ∂volume.restrict (Ioc 0 T), ∀ᵐ x, ∀ b, inner ℂ (magnetic b) (g s x) = 0)
    (i : Integrable g) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖forced u g t + V‖^2 - ‖u+V‖^2 = ‖forced u g t‖^2 - ‖u‖^2 := by
  obtain ⟨G,d,k,h⟩ := CurvedFace.cut_regular (show IsCompact (cthickening T A) from cp.cthickening) op clear (by norm_num) c
  let Y := magnetic ∘ G
  have cg : ContDiff ℝ 1 Y := magnetic.contDiff.comp d
  have kg : HasCompactSupport Y := k.comp_left (map_zero magnetic)
  have m : MemLp Y 2 volume := cg.continuous.memLp_of_hasCompactSupport kg
  have b := curl_reg cg kg
  have n : MemLp (curlFull Y) 2 volume :=
    (((b 0).1.add (b 1).1).add (b 2).1).memLp_of_hasCompactSupport
      (((b 0).2.add (b 1).2).add (b 2).2)
  have j x := d.differentiable (by simp) x
  have eq : ∀ᵐ x, x ∈ cthickening t A → V x = m.toLp _ x := by
    filter_upwards [v,m.coeFn_toLp] with x e y l
    rw [e,y]
    exact congrArg magnetic (h x (cthickening_mono ht.2 A l)).self_of_nhds.symm
  rw [replace_static (exterior_frozen cp st src i ht) eq]
  refine graph_work (classical_graph cg kg m.coeFn_toLp n.coeFn_toLp) i ht.1 ?_ ?_ ?_
  · filter_upwards [ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl) el]
      with s a
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [m.coeFn_toLp,a] with x e y
    rw [e]
    exact y _
  · intro s hs
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    have q := hs.2.trans ht.2
    filter_upwards [exterior_frozen cp st src i (show s ∈ Icc 0 T from ⟨hs.1,q⟩),
      n.coeFn_toLp,um] with x e y ⟨b,bx⟩
    rw [y]
    by_cases hx : x ∈ cthickening s A
    · have l := cthickening_mono q A hx
      have a : fieldCurl G x = 0 := by
        rw [fieldCurl,(h x l).fderiv_eq]
        exact z x (clear l)
      rw [show curlFull Y x = 0 from magnetic_curl x (j x) a,inner_zero_right]
      rfl
    rw [e hx,bx]
    exact magnetic_orthogonal_curl b x (j x)
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [m.coeFn_toLp,n.coeFn_toLp] with x e y
  rw [e,y]
  exact magnetic_orthogonal_curl _ x (j x)

end PlasmaLean.Circular.Construction.Flow.Persist.WaveZone
