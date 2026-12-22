/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingNarrowReal

/-! # Real metric estimates for frequencies near a marked seed -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Real Metric Filter Topology
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton

variable {W : Set ℝ} {g : ℝ → MetricData} {J : ℝ → Label} {s x β δ B : ℝ}


private theorem coeff_near {F : ℝ → Angular} {R : ℝ → Label}
    (h : SweepLip W (Newton.strip s) F) (ps : 0 < s) (hx : x ∈ W)
    (eq : ∀ y ∈ W, ∀ p, F y (embedPoint p) = (R y p : ℂ)) {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ y in 𝓝 x, y ∈ W → ∀ p, |R y p - R x p| ≤ ε := by
  obtain ⟨M,pm,_,b⟩ := h
  filter_upwards [ball_mem_nhds x (show 0 < ε/(M+1) by positivity)] with y hy mem p
  have k := b y mem x hx (embedPoint p) (by simp [Newton.strip,embedPoint,ps])
  rw [eq y mem,eq x hx,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at k
  rw [mem_ball,Real.dist_eq,lt_div_iff₀ (by positivity)] at hy
  linarith [abs_nonneg (y-x)]

theorem PeriodicData.real_stable {K Y : Map3} (h : PeriodicData W g J s) (ps : 0 < s)
    (hx : x ∈ W) (seed : MarkedSeed K Y x β) (eg : g x = induced K Y) (ej : J x = seed.F)
    (pd : 0 < δ) (base : (g x).RealBounds (J x) δ B) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ W ∩ ball x ε, (g y).RealBounds (J y) (δ/2) (B+1) := by
  obtain ⟨_,_,ε,_,_,pe,some⟩ := h.real_near ps hx seed eg ej
  let f := periodicMetric ∘ g
  let P := periodicComponent J (1,0)
  let D := fun y z => (f y).det z
  let L := fun y z => (f y).disc 0 z (P y z)
  have ex (y) (hy : y ∈ W) : (f y).Extends (g y) := (h.2.2.2 y hy).1
  have an (y) (hy : y ∈ W) (z) (hz : z ∈ Newton.strip s) := (h.2.2.2 y hy).2.2.2.2 z hz
  have ep (y) (hy : y ∈ W) (p) :
      P y (embedPoint p) = (fderiv ℝ (J y) p (1,0) : ℂ) := (h.2.2.2 y hy).2.2.1.first p
  have ed (y) (hy : y ∈ W) (p) : D y (embedPoint p) = ((g y).det p : ℂ) := by
    obtain ⟨a,b,c,_⟩ := ex y hy p
    simp [D,ComplexMetric.det,a,b,c,MetricData.det]
  have el (y) (hy : y ∈ W) (p) : L y (embedPoint p) =
      ((g y).disc 0 p (fderiv ℝ (J y) p (1,0)) : ℂ) := by
    obtain ⟨a,b,c,e⟩ := ex y hy p
    simp [L,ComplexMetric.disc,ComplexMetric.level,ComplexMetric.det,a,b,c,e,ep y hy,
      MetricData.disc,MetricData.level,MetricData.det]
  obtain ⟨la,lb,lc,le⟩ := h.1
  have ld : SweepLip W (Newton.strip s) D := by
    simpa only [D,f,ComplexMetric.det,pow_two,sub_eq_add_neg] using
      (la.mul lc).add (lb.mul lb).neg
  have ll : SweepLip W (Newton.strip s) L := by
    simpa only [L,f,P,D,ComplexMetric.disc,ComplexMetric.level,mul_zero,add_zero,
      pow_two,sub_eq_add_neg] using (lc.mul le).add (ld.mul (h.2.1.mul h.2.1)).neg

  have dc := coeff_near (R := fun y => (g y).c) lc ps hx (fun y hy p => (ex y hy p).2.2.1) one_pos
  have de := coeff_near (R := fun y => (g y).e) le ps hx (fun y hy p => (ex y hy p).2.2.2) one_pos
  have dd := coeff_near (R := fun y => (g y).det) ld ps hx ed
    (show 0 < min 1 (δ/2) by positivity)
  have dp := coeff_near (R := fun y p => fderiv ℝ (J y) p (1,0)) h.2.1 ps hx ep one_pos
  have dl := coeff_near (R := fun y p => (g y).disc 0 p (fderiv ℝ (J y) p (1,0))) ll ps hx el
    (show 0 < δ^2/2 by positivity)
  suffices event : ∀ᶠ y in 𝓝 x, y ∈ W → (g y).RealBounds (J y) (δ/2) (B+1) by
    obtain ⟨r,pr,sub⟩ := Metric.mem_nhds_iff.mp event
    exact ⟨r,pr,fun _ hy => sub hy.2 hy.1⟩
  filter_upwards [ball_mem_nhds x pe,dc,de,dd,dp,dl] with y m c e d p l hy
  have a := some y ⟨hy,m⟩
  refine ⟨a.ca,a.cb,a.cc,a.ce,a.pos,?_,?_,?_,?_,?_⟩
  · intro z; linarith [(abs_le.mp (c hy z)).2,base.top z]
  · intro z; linarith [(abs_le.mp (e hy z)).2,base.energy z]
  · intro z
    obtain ⟨u,v⟩ := abs_le.mp (d hy z)
    obtain ⟨lo,hi⟩ := base.determinant z
    constructor <;> linarith [min_le_left 1 (δ/2),min_le_right 1 (δ/2)]
  · intro z
    obtain ⟨u,v⟩ := abs_le.mp (p hy z)
    obtain ⟨lo,hi⟩ := abs_le.mp (base.momentum z)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  intro z
  linarith [(abs_le.mp (l hy z)).1,base.margin z,sq_nonneg δ]

end PlasmaLean.Circular.Construction.Flow.Persist
