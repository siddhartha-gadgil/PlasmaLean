/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingStraight
public import PlasmaLean.Design.CircularMovingReal
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! # Uniform control of the three pressure coefficients on compact sets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric JetData
open scoped Interval

namespace MetricSheet

abbrev Packet := ℂ × ℂ × ℂ × ℂ × ℂ × ℂ

def packet {t m M β : ℝ} (S : MetricSheet t m M β) (v : Angles) : Packet :=
  (S.f.a v,S.f.b v,S.f.c v,S.f.e v,S.P v,t)

namespace Packet

def det (p : Packet) := p.1*p.2.2.1-p.2.1^2
def level (p : Packet) := p.2.2.2.1 + 2*p.2.2.2.2.2
def mom (p : Packet) := p.2.2.2.2.1
def before (p : Packet) := p.2.2.1*p.2.2.2.1 - det p*(mom p)^2
def after (p : Packet) := p.2.2.1*level p - det p*(mom p)^2
def start (p : Packet) := Complex.sqrt (before p)
def finish (p : Packet) := Complex.sqrt (after p)
def valid (p : Packet) := before p ∈ Complex.slitPlane ∧ after p ∈ Complex.slitPlane ∧
    finish p + start p ≠ 0

def values (p : Packet) : ℂ × ℂ × ℂ :=
  (-2/(finish p + start p), -2*det p*mom p/((finish p+start p)*finish p*start p),
    det p*level p/(finish p)^3)

theorem smooth {p : Packet} (h : valid p) : ContDiffAt ℂ 1 values p := by
  have a : ContDiffAt ℂ 1 start p := by
    unfold start Complex.sqrt
    have hp := (analyticAt_id.cpow (analyticAt_const (v := (2:ℂ)⁻¹)) h.1).contDiffAt (n := 1)
    exact hp.comp p (show ContDiffAt ℂ 1 before p by unfold before det mom; fun_prop)
  have b : ContDiffAt ℂ 1 finish p := by
    unfold finish Complex.sqrt
    have hp := (analyticAt_id.cpow (analyticAt_const (v := (2:ℂ)⁻¹)) h.2.1).contDiffAt (n := 1)
    exact hp.comp p (show ContDiffAt ℂ 1 after p by unfold after level det mom; fun_prop)
  have nz (z : ℂ) (hz : z ∈ Complex.slitPlane) : Complex.sqrt z ≠ 0 := by
    intro e
    have h' := ComplexMetric.square z
    rw [e,zero_pow (by decide : 2 ≠ 0)] at h'
    exact Complex.slitPlane_ne_zero hz h'.symm
  have u : start p ≠ 0 := nz _ h.1
  have v : finish p ≠ 0 := nz _ h.2.1
  have d := h.2.2
  unfold values det mom level
  fun_prop (disch := first | exact d | exact mul_ne_zero (mul_ne_zero d v) u | exact pow_ne_zero _ v)

theorem bounds {U : Set Packet} (c : IsCompact U) (ok : ∀ p ∈ U, valid p) :
    ∃ L : ℝ, 0 < L ∧ (∀ p ∈ U, ‖values p‖ ≤ L) ∧
      ∀ p ∈ U, ∀ q ∈ U, ‖values p-values q‖ ≤ L*‖p-q‖ := by
  have localLip : LocallyLipschitzOn U values := by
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

end Packet

theorem packet_values {t m M β : ℝ} (S : MetricSheet t m M β) (v : Angles) :
    Packet.values (S.packet v) = (S.energyCoef v,S.velocityCoef v,S.twistCoef v) := by
  simp [Packet.values,Packet.finish,Packet.start,Packet.before,Packet.after,Packet.det,
    Packet.mom,Packet.level,packet,energyCoef,velocityCoef,twistCoef,rootAt,
    ComplexMetric.det,ComplexMetric.root,ComplexMetric.disc,ComplexMetric.level]

end MetricSheet
end PlasmaLean.Circular.CoilControl.Newton
