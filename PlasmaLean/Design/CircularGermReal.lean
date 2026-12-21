/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGermRegular
public import PlasmaLean.Design.CircularGermExtension
public import PlasmaLean.Design.CircularGermLift

/-! # Constructing complex surface data from real analytic equations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

structure RealSurface (g : MetricData) (ω : ℝ) where
  hol : ∀ F ∈ ({g.a,g.b,g.c,g.e} : Set Label), AnalyticOnNhd ℝ F univ
  pa : ∀ F ∈ ({g.a,g.b,g.c,g.e} : Set Label), ∀ x y, F (x+2*π,y) = F (x,y)
  pu : ∀ F ∈ ({g.a,g.b,g.c,g.e} : Set Label), ∀ x y, F (x,y+2*π) = F (x,y)
  hc : ∀ z, 0 < g.c z
  pd : ∀ z, 0 < g.det z
  pe : ∀ z, 0 < g.e z
  F : Label
  c : ℝ
  af : AnalyticOnNhd ℝ F univ
  fx : ∀ x y, F (x+2*π,y) = F (x,y)
  fu : ∀ x y, F (x,y+2*π) = F (x,y)+2*π*c
  en : ∀ z, g.energy z (fderiv ℝ F z (1,0)) (fderiv ℝ F z (0,1)) = g.e z
  flow : ∀ z, let p := fderiv ℝ F z (1,0)
              let q := fderiv ℝ F z (0,1)
              0 < g.b z*p + g.c z*q ∧ g.a z*p + g.b z*q = ω*(g.b z*p + g.c z*q)

namespace RealSurface
variable {g : MetricData} {ω : ℝ} (a : RealSurface g ω)

include a in
theorem extend : Nonempty (Surface g ω) := by
  have ex (F) (h : F ∈ ({g.a,g.b,g.c,g.e} : Set Label)) :=
    periodic_complexification F (a.hol F h) (a.pa F h) (a.pu F h)
  obtain ⟨A,ea,ax,au,ha⟩ := ex g.a (by simp)
  obtain ⟨B,eb,bx,bu,hb⟩ := ex g.b (by simp)
  obtain ⟨C,ec,cx,cu,hc⟩ := ex g.c (by simp)
  obtain ⟨E,ee,ex',eu,he⟩ := ex g.e (by simp)
  let f : ComplexMetric := ⟨A,B,C,E⟩
  obtain ⟨l,s,ps,sm,re,id,zero,eq⟩ := analytic_lift a.af a.fx a.fu periodic_complexification
  have sl : slice l.W = a.F := by
    funext z
    change (l.W (embedPoint z)).re = a.F z
    rw [eq,Complex.ofReal_re]
  refine ⟨⟨g.regular_of_periodic a.hol a.pa a.pu a.hc a.pd a.pe,f,
    fun z => ⟨ea z,eb z,ec z,ee z⟩,⟨?_⟩,?_,l,s,ps,sm,re,id,zero,
    fun z => fderiv ℝ a.F z (1,0),fun z => fderiv ℝ a.F z (0,1),?_,?_,
    a.en,fun z => (a.flow z).1,fun z => (a.flow z).2⟩⟩
  · intro F h x y
    simp only [f,mem_insert_iff,mem_singleton_iff] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact ⟨ax x y,au x y⟩
    · exact ⟨bx x y,bu x y⟩
    · exact ⟨cx x y,cu x y⟩
    · exact ⟨ex' x y,eu x y⟩
  · intro z F h
    simp only [f,mem_insert_iff,mem_singleton_iff] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact ha z
    · exact hb z
    · exact hc z
    · exact he z
  · intro z
    apply Complex.ext
    · simp [← sl,slice_deriv ps sm.w,Labels.state,readState,embedPoint]
    · exact (Labels.derivatives_real ps sm re z).2.2.2.2
  · intro z
    apply Complex.ext
    · simp [← sl,slice_deriv ps sm.w,Labels.state,readState,embedPoint]
    · exact (Labels.derivatives_real ps sm re z).2.2.2.1

end RealSurface

end PlasmaLean.Circular.CoilControl.Newton
