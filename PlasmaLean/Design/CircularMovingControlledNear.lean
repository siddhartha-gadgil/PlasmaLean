/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingControlledWindow

/-! # Real metric estimates for frequencies near a marked seed -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Real Metric Filter Topology
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton

variable {W : Set ℝ} {g : ℝ → MetricData} {J : ℝ → Label} {s x β : ℝ}

theorem CoeffControl.restrict {C : ℝ} {F : ℝ → Angular} {U : Set ℝ}
    (h : CoeffControl W s C F) (sub : U ⊆ W) : CoeffControl U s C F :=
  ⟨fun y hy => h.1 y (sub hy),fun y hy z hz => h.2 y (sub hy) z (sub hz)⟩

theorem ControlledData.restrict {C : ℝ} {U : Set ℝ}
    (h : ControlledData W g J s C) (sub : U ⊆ W) : ControlledData U g J s C := by
  obtain ⟨⟨⟨a,b,c,e⟩,p,q,t⟩,ka,kb,kc,ke,kp,kq⟩ := h
  exact ⟨⟨⟨a.restrict sub,b.restrict sub,c.restrict sub,e.restrict sub⟩,
    p.restrict sub,q.restrict sub,fun y hy => t y (sub hy)⟩,ka.restrict sub,kb.restrict sub,
    kc.restrict sub,ke.restrict sub,kp.restrict sub,kq.restrict sub⟩

private theorem trace_change {F : ℝ → Angular} {R : ℝ → Label}
    (h : SweepLip W (Newton.strip s) F) (ps : 0 < s) (hx : x ∈ W)
    (eq : ∀ y ∈ W, ∀ p, F y (embedPoint p) = (R y p : ℂ))
    {m : ℝ} (pm : 0 < m) :
    ∀ᶠ y in 𝓝 x, y ∈ W → ∀ p, |R y p - R x p| ≤ m := by
  obtain ⟨M,pm',_,lip⟩ := h
  have c : Continuous (fun y => M*|y-x|) := by fun_prop
  filter_upwards [c.continuousAt.eventually (gt_mem_nhds (by simpa using pm : M*|x-x| < m))] with y hy
  intro my p
  have est := (lip y my x hx (embedPoint p) (by simp [Newton.strip,embedPoint,ps])).trans hy.le
  simpa only [eq y my p,eq x hx p,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using est

theorem PeriodicData.controlled_near {K Y : Map3} (h : PeriodicData W g J s) (ps : 0 < s)
    (hx : x ∈ W) (seed : MarkedSeed K Y x β) (eg : g x = induced K Y) (ej : J x = seed.F)
    {ρ B : ℝ} (pρ : 0 < ρ) (pb : 0 < B) (real : (g x).RealBounds (J x) (2*ρ) (B/2)) :
    ∀ᶠ y in 𝓝 x, y ∈ W → (g y).RealBounds (J y) ρ B := by
  obtain ⟨_,_,ε,_,_,pe,tame⟩ := h.real_near ps hx seed eg ej
  let f := periodicMetric ∘ g
  let P := periodicComponent J (1,0)
  let D := fun y z => (f y).det z
  let L := fun y z => (f y).disc 0 z (P y z)
  have ex (y) (hy : y ∈ W) : (f y).Extends (g y) := (h.2.2.2 y hy).1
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
  have c := trace_change (R := fun y => (g y).c) lc ps hx
    (fun y hy p => (ex y hy p).2.2.1) (half_pos pb)
  have e := trace_change (R := fun y => (g y).e) le ps hx
    (fun y hy p => (ex y hy p).2.2.2) (half_pos pb)
  have d := trace_change ld ps hx ed (lt_min pρ (half_pos pb))
  have l := trace_change ll ps hx el (sq_pos_of_pos pρ)
  have p := trace_change h.2.1 ps hx ep (half_pos pb)
  filter_upwards [ball_mem_nhds x pe,c,e,d,l,p] with y near cy ey dy ly py
  intro hy
  have reg := tame y ⟨hy,near⟩
  refine ⟨reg.ca,reg.cb,reg.cc,reg.ce,reg.pos,?_,?_,?_,?_,?_⟩
  · intro z
    linarith [(abs_le.mp (cy hy z)).2,real.top z]
  · intro z
    linarith [(abs_le.mp (ey hy z)).2,real.energy z]
  · intro z
    obtain ⟨lo,hi⟩ := le_min_iff.mp (dy hy z)
    exact ⟨by linarith [(abs_le.mp lo).1,(real.determinant z).1],
      by linarith [(abs_le.mp hi).2,(real.determinant z).2]⟩
  · intro z
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (py hy z),abs_le.mp (real.momentum z)]
  intro z
  linarith [(abs_le.mp (ly hy z)).1,real.margin z,sq_nonneg ρ]

end PlasmaLean.Circular.Construction.Flow.Persist
