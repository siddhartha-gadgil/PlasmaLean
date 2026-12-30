/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditOuterSelection

/-! # A uniform budget for both angular errors and secants -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric
open scoped Interval

namespace OuterAudit

open MetricSheet MetricData.RealBounds SecantAudit
open PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.ReferenceAudit (xsecant)

variable {t β ρ B r N μ : ℝ} {W Y : Set ℝ}
  {K : ℝ → Map3} {G : Space → Space} {d : Settings}
  {S : ℝ → MetricSheet t (lower ρ B) (upper B r) β}

theorem Data.margin (a : Data K G d W Y ρ B r N μ N S)
    (pρ : 0 < ρ) (pB : 0 < B) (hr : r ∈ Ioc (0:ℝ) (ρ/2))
    (cap : d.r ≤ radius ρ B) (ht : 0 ≤ t) {x : ℝ} (hx : x ∈ W) :
    (S x).g.ShiftMargin t d.r (S x).r (S x).F :=
  (a.seed _ hx).2.2.1.shift_small pρ pB ht (by rwa [(a.seed _ hx).2.1]) cap

/-- C is chosen before selecting the pressure, labels or frequencies. -/
theorem schedule (d : Settings) (κ : ℝ) {ρ B r N μ : ℝ}
    (pρ : 0 < ρ) (pB : 0 < B) (hr : r ∈ Ioc (0:ℝ) (ρ/2))
    (cap : d.r ≤ radius ρ B) (rad : d.ρ = 4) (pμ : 0 < μ) (pn : 1 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ D : ℝ in 𝓝[>] 0,
      ∀ {t β : ℝ} {W Y : Set ℝ} {K : ℝ → Map3} {G : Space → Space}
        {S : ℝ → MetricSheet t (lower ρ B) (upper B r) β},
      D = √t → t ∈ Ioc (0:ℝ) 1 →
      Data K G d W Y ρ B r N μ N S →
      ∀ x ∈ W, ∀ y ∈ W, y < x → ∀ f ∈ Y, f ∈ threeWindow d.γ 1 κ →
      x-y ≤ D → |y-f| ≤ D → |x-f| ≤ D →
        Accurate (S y).relative f D C ∧ Accurate (S x).relative f D C ∧
        0 < qmean (S y) ∧
        |(theta (S x) f - theta (S y) f)/(x-y) + 1/qmean (S y)| ≤ C*D := by
  obtain ⟨A,pa,make⟩ := compact_comparison (Packet.compact N μ) (Packet.region_valid pμ) pn
  have pm : 0 < lower ρ B := by unfold lower; positivity
  have pM : 0 < upper B r := by have := hr.1; unfold upper; positivity
  obtain ⟨σ,U,V,C,_,pu,_,pc,tune⟩ := d.tune_moving κ A A A (1/lower ρ B) pm pa.le
  let L := C+2*((C+1/lower ρ B)*(C/U))
  have le : C ≤ L := by unfold L; exact le_add_of_nonneg_right (by positivity)
  refine ⟨L,pc.trans_le le,?_⟩
  filter_upwards [tune] with D good
  intro t β W Y K G S eq ht data x hx y hy lt f hf fκ wd ny nx
  subst D
  obtain ⟨run,budget⟩ := good
  obtain ⟨_,e,g,_⟩ := data.seed y hy
  obtain ⟨Q,avg,lo,hi,cont⟩ := (S y).average g pρ pB ⟨ht.1.le,ht.2⟩
    (by rw [e]; linarith [hr.2])
  rw [e] at hi
  have pq := pm.trans_le lo
  have h := make (q := d.plan run) rad lt (Real.sqrt_pos.2 ht.1)
    (Real.sqrt_le_one.mpr ht.2) (by rw [abs_of_pos ht.1,Real.sq_sqrt ht.1.le])
    (data.mark _ hy) (data.mark _ hx) cont avg (fun z hz =>
      ⟨(data.samples _ hy z hz).1.1.1,(data.samples _ hx z hz).1.1.1,
        (norm_fst_le _).trans (data.lip _ hx _ hy lt z hz)⟩)
  obtain ⟨w,cost⟩ := budget f fκ
  have up := one_div_le_one_div_of_le pm lo
  obtain ⟨quad,l,k⟩ := pair h pu pa.le pc.le pm pM (cost Q up)
    pq (one_div_le_one_div_of_le pq hi) up (data.tube _ hx _ hy lt run h _ hf)
    (data.margin pρ pB hr cap ht.1.le hy) (data.margin pρ pB hr cap ht.1.le hx) wd ny nx
  obtain ⟨p,_,b⟩ := xsecant quad pm pM wd ny
  exact ⟨l,k,p,b.trans (mul_le_mul_of_nonneg_right le (Real.sqrt_nonneg _))⟩

end OuterAudit
end PlasmaLean.Circular.CoilControl.Newton
