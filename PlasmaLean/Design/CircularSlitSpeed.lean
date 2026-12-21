/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSlitLabels

/-! # Uniform positive azimuthal speed from compactness -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton

open Set Real
namespace ComplexMetric

theorem speed {f : ComplexMetric} {g : MetricData} (ext : f.Extends g) (reg : g.Regular)
    (per : f.Periodic) {l : Labels} {s : ℝ} (hs : 0 < s) (sm : l.Smooth s)
    {p q : Label} (w : ∀ z, (l.state (embedPoint z)).2.2.2.2 = (p z:ℂ))
    (y : ∀ z, (l.state (embedPoint z)).2.2.2.1 = (q z:ℂ))
    (az : ∀ z, 0 < g.b z*p z + g.c z*q z) :
    ∃ δ B : ℝ, 0 < δ ∧ (∀ z, |p z| ≤ B) ∧ ∀ z, δ ≤ g.b z*p z + g.c z*q z := by
  have st : Continuous (fun z => l.state (embedPoint z)) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (sm.continuous_state (z := embedPoint z) (by simp [embedPoint,strip,hs])).comp
      (by unfold embedPoint; fun_prop)
  have cp : Continuous p := by
    simpa only [Function.comp_def, w, Complex.ofReal_re] using
      Complex.continuous_re.comp st.snd.snd.snd.snd
  have cq : Continuous q := by
    simpa only [Function.comp_def, y, Complex.ofReal_re] using
      Complex.continuous_re.comp st.snd.snd.snd.fst
  let A (z : ℝ × ℝ) := g.b z*p z + g.c z*q z
  have ca : Continuous A := (reg.cb.mul cp).add (reg.cc.mul cq)
  let D (z : Angles) := (f.b z, f.c z, (l.state z).2.2.2)
  have da (b : ℝ) : Function.Periodic (fun a : ℝ => D (embedPoint (a,b))) (2*π) := by
    intro a
    simp [D, embedPoint, (per.per f.b (by simp) a b).1, (per.per f.c (by simp) a b).1,
      (sm.periods a b).1]
  have du (a : ℝ) : Function.Periodic (fun b : ℝ => D (embedPoint (a,b))) (2*π) := by
    intro b
    simp [D, embedPoint, (per.per f.b (by simp) a b).2, (per.per f.c (by simp) a b).2,
      (sm.periods a b).2]
  let K := Icc (0:ℝ) (2*π) ×ˢ Icc (0:ℝ) (2*π)
  have reduce (z : ℝ × ℝ) : ∃ r ∈ K, p r = p z ∧ A r = A z := by
    obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos z.1 0
    obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos z.2 0
    let r := (z.1-m • (2*π),z.2-n • (2*π))
    have eq : D (embedPoint r) = D (embedPoint z) :=
      ((du r.1).zsmul n).sub_eq z.2 |>.trans (((da z.2).zsmul m).sub_eq z.1)
    have vals (t) : D (embedPoint t) = ((g.b t:ℂ),(g.c t:ℂ),(q t:ℂ),(p t:ℂ)) :=
      Prod.ext (ext t).2.1 (Prod.ext (ext t).2.2.1 (Prod.ext (y t) (w t)))
    rw [vals, vals] at eq
    simp only [Prod.mk.injEq,Complex.ofReal_inj] at eq
    refine ⟨r,⟨by simpa [r] using Ico_subset_Icc_self hm,by simpa [r] using Ico_subset_Icc_self hn⟩,
      eq.2.2.2,?_⟩
    simp only [A,eq.1,eq.2.1,eq.2.2.1,eq.2.2.2]
  have compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have ne : K.Nonempty := ⟨(0,0),⟨le_rfl,two_pi_pos.le⟩,⟨le_rfl,two_pi_pos.le⟩⟩
  obtain ⟨a,_,ha⟩ := compact.exists_isMinOn ne ca.continuousOn
  obtain ⟨b,_,hb⟩ := compact.exists_isMaxOn ne cp.abs.continuousOn
  refine ⟨A a,|p b|,az a,?_,?_⟩
  · intro z
    obtain ⟨r,hr,e,_⟩ := reduce z
    rw [← e]
    exact hb hr
  · intro z
    obtain ⟨r,hr,_,e⟩ := reduce z
    exact (ha hr).trans_eq e

end ComplexMetric
end PlasmaLean.Circular.CoilControl.Newton
