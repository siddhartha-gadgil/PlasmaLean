/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingMetricMatch

/-! # First angular derivative after the flat Newton step -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Metric

open Set Filter Topology

namespace Setup.Sequence

theorem first_column {q : Plan} {u : Setup q} {freq : ℝ} {w : Allowed q freq}
    {G : ℕ → Lift} (h : u.Sequence w G) (seed : u.seed = flatLift)
    {D A B C K Q : ℝ} {t : ℂ → ℂ} (bounds : u.FirstBounds w D A B C K Q t)
    {s : ℝ} (hs : (s:ℂ) ∈ ball (0:ℂ) q.ρ) (z : ℝ × ℝ) :
    |fderiv ℝ (slice (G 1 s).W) z (1,0) - (G 1 s).b.re| ≤ (w.atStep 0).slope (A+A) * D^2 := by
  have first : ∃ d : u.Data (w.atStep 0) u.seed, G 1 = d.update := by
    have e := h.up 0
    rw [h.init] at e
    exact e
  obtain ⟨d,eq⟩ := first
  let p := w.atStep 0
  let b := d.f s
  let v : Angles := (z.1,z.2)
  have hz : v ∈ strip (p.s-p.σ) := by simp [v,strip,sub_pos.mpr p.mid]
  have reg := d.reg s hs
  have va := reg.valid.va_refined (bounds d s hs).2.1
  have sm := ((d.smooth (by rw [seed]; exact flat_disc _ _)).smooth s hs).w
  have pp : 0 < p.s-p.σ-p.σ := by linarith [p.room]
  have same : (d.update s).W =ᶠ[𝓝 v]
      fun x => b.v p.ω x + b.beta p.ω*x.1 + b.kappa p.ω*x.2 := by
    filter_upwards [(strip_open p.s).mem_nhds (smaller (sub_le_self _ p.hs.le) hz)] with x hx
    have e := (d.base s hs x hx).symm
    simp only [seed,flat_state] at e
    simp only [JetData.base,Prod.mk.injEq] at e
    have pj := e.2.2.2.2
    simp only [Data.update,Labels.advance,updateW,pj,zero_mul,seed,flatLift,zero_add]
    rfl
  have dv := (reg.valid.energy.1.hol v hz).hasFDerivAt
  have dw := (dv.fun_add (hasFDerivAt_fst.const_mul (b.beta p.ω))).fun_add
    (hasFDerivAt_snd.const_mul (b.kappa p.ω))
  rw [eq,slice_deriv pp sm]
  simp only [Complex.ofReal_one,Complex.ofReal_zero]
  change |(fderiv ℂ (d.update s).W v (1,0)).re - (d.update s).b.re| ≤ _
  rw [same.fderiv_eq,dw.fderiv]
  simpa [Data.update,Labels.advance,seed,flatLift,Sources.va,b,p] using
    (Complex.abs_re_le_norm _).trans (va.bound v hz)

end Setup.Sequence
end PlasmaLean.Circular.CoilControl.Newton
