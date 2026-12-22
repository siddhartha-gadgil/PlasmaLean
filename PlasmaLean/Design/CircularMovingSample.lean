/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingPeriodicReturn

/-! # Uniform control of the pressure functions off the central graph -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric JetData
open scoped Interval

namespace MetricSheet

abbrev Sample := Packet × ℂ × ℂ × ℂ

namespace Sample

def shifted (p : Sample) := p.2.2.1 + Packet.mom p.1
def disc (p : Sample) := p.1.2.2.1 * Packet.level p.1 - Packet.det p.1 * (shifted p)^2
def root (p : Sample) := Complex.sqrt (disc p)
def valid (p : Sample) := disc p ∈ Complex.slitPlane ∧ p.1.2.2.1 ≠ 0 ∧ p.2.2.2 ≠ 0

def outputs (p : Sample) : ℂ × ℂ × ℂ :=
  (p.2.1 + (p.1.2.1*shifted p - root p)/p.1.2.2.1,
    (p.1.2.1 + Packet.det p.1*shifted p/root p)/p.1.2.2.1,
    Packet.det p.1 * Packet.level p.1 / (root p)^3 / p.2.2.2^2)

theorem smooth {p : Sample} (h : valid p) : ContDiffAt ℂ 1 outputs p := by
  have a : ContDiffAt ℂ 1 root p := by
    unfold root Complex.sqrt
    have hp := (analyticAt_id.cpow (analyticAt_const (v := (2:ℂ)⁻¹)) h.1).contDiffAt (n := 1)
    exact hp.comp p (show ContDiffAt ℂ 1 disc p by
      unfold disc shifted Packet.level Packet.det Packet.mom
      fun_prop)
  have u : root p ≠ 0 := by
    intro e
    have h' : (root p)^2 = disc p := ComplexMetric.square _
    rw [e,zero_pow (by decide : 2 ≠ 0)] at h'
    exact Complex.slitPlane_ne_zero h.1 h'.symm
  unfold outputs shifted Packet.mom Packet.det Packet.level
  fun_prop (disch := first | exact h.2.1 | exact u | exact pow_ne_zero _ u | exact pow_ne_zero _ h.2.2)

theorem valid_open : IsOpen {p : Sample | valid p} := by
  have c : Continuous disc := by
    unfold disc shifted Packet.mom Packet.det Packet.level
    fun_prop
  exact (Complex.isOpen_slitPlane.preimage c).inter
    ((isOpen_ne_fun (by fun_prop) continuous_const).inter
      (isOpen_ne_fun (by fun_prop) continuous_const))

theorem bounds {U : Set Sample} (c : IsCompact U) (ok : ∀ p ∈ U, valid p) :
    ∃ L : ℝ, 0 < L ∧ (∀ p ∈ U, ‖outputs p‖ ≤ L) ∧
      ∀ p ∈ U, ∀ q ∈ U, ‖outputs p-outputs q‖ ≤ L*‖p-q‖ := by
  have localLip : LocallyLipschitzOn U outputs := by
    intro p hp
    obtain ⟨K,V,hv,lip⟩ := (smooth (ok p hp)).exists_lipschitzOnWith
    exact ⟨K,V,mem_nhdsWithin_of_mem_nhds hv,lip⟩
  obtain ⟨K,lip⟩ := localLip.exists_lipschitzOnWith_of_compact c
  obtain ⟨B,bd⟩ := c.exists_bound_of_continuousOn lip.continuousOn
  refine ⟨max 1 (max B K),lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun p hp => (bd p hp).trans ((le_max_left _ _).trans (le_max_right _ _)),?_⟩
  intro p hp q hq
  simp only [← dist_eq_norm]
  exact (lip.dist_le_mul p hp q hq).trans (mul_le_mul_of_nonneg_right
    ((le_max_right _ _).trans (le_max_right _ _)) dist_nonneg)

def base (N μ : ℝ) : Set Sample :=
  ((Packet.region N μ ∩ {p : Packet | μ ≤ ‖p.2.2.1‖}) ×ˢ
    (closedBall 0 N ×ˢ {(0,1)}))

theorem base_valid {N μ : ℝ} (pm : 0 < μ) :
    base N μ ⊆ {p : Sample | valid p} := by
  rintro ⟨p,q,v,j⟩ ⟨⟨h,hc⟩,_,hv⟩
  have e : (v,j) = ((0:ℂ),(1:ℂ)) := hv
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  refine ⟨?_,norm_pos_iff.mp (pm.trans_le hc),one_ne_zero⟩
  simpa [disc,shifted,Packet.after] using (Packet.region_valid pm p h).2.1

theorem neighborhood {N μ : ℝ} (pm : 0 < μ) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
    let S := cthickening r (base N μ)
    (∀ p ∈ S, valid p ∧ ‖outputs p‖ ≤ C) ∧
    ∀ p ∈ S, ∀ q ∈ S, ‖outputs p-outputs q‖ ≤ C*‖p-q‖ := by
  have cp : IsCompact (base N μ) := by
    exact ((Packet.compact N μ).inter_right (isClosed_le continuous_const (by fun_prop))).prod
      ((isCompact_closedBall 0 N).prod isCompact_singleton)
  obtain ⟨r,pr,sub⟩ := cp.exists_cthickening_subset_open valid_open (base_valid pm)
  obtain ⟨C,pc,bd,lip⟩ := bounds cp.cthickening (fun _ h => sub h)
  exact ⟨r,C,pr,pc,fun p h => ⟨sub h,bd p h⟩,lip⟩

end Sample
end MetricSheet
end PlasmaLean.Circular.CoilControl.Newton
