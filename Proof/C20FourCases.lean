module
import all C20FourSparseTransport
import all C20FourEndsTransport
import all Odd35LowWitness

namespace Erdos556External.C20FourCases
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35LowData Odd35LowPattern Odd35LowPhysical Odd34FourFanData Odd35LowWitness
open scoped Classical
set_option autoImplicit false
universe u

private theorem profiles_exhaust (i j : Fin 5) (far : i.val+1 < j.val)
    (extra : Option (Fin 5)) (permitted : noCollision i j extra=true) :
    ∃ code : Fin 7,∀ k : Fin 5,back extra i j k=true ↔ k∈profile code := by
  have audit : ∀ (i j : Fin 5), i.val+1 < j.val → ∀ extra : Option (Fin 5),
      noCollision i j extra=true → ∃ code : Fin 7,∀ k : Fin 5,back extra i j k=true ↔ k∈profile code := by
    decide +kernel
  exact audit i j far extra permitted

private theorem stepAt {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 5)
    (i j : Fin 5) (successor : i.val+1=j.val) : G.Adj (Q.vertex i) (Q.vertex j) := by
  let t : Fin 4 := ⟨i.val,by have := j.isLt;omega⟩
  have one : t.castSucc=i := Fin.ext rfl
  have two : t.succ=j := Fin.ext successor
  have step : G.Adj (Q.vertex t.castSucc) (Q.vertex t.succ) := Q.step t
  rwa [one,two] at step

private theorem core_agrees {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 5)
    (M : Model) (same : ∀ e : Fin 6, e∈M.chords ↔ G.Adj (Q.vertex (chord e).1) (Q.vertex (chord e).2))
    (x y : Fin 5) : core M x y=true ↔ G.Adj (Q.vertex x) (Q.vertex y) := by
  unfold core
  simp only [decide_eq_true_eq]
  constructor
  · rintro (next|before|⟨e,member,eq⟩)
    · exact stepAt G Q x y next
    · exact (stepAt G Q y x before).symm
    have hit := (same e).mp member
    rw [eq] at hit
    by_cases order : x<y
    · exact by simpa [normalized,order] using hit
    exact (by simpa [normalized,order] using hit.symm)
  intro edge
  by_cases next : x.val+1=y.val
  · exact .inl next
  by_cases previous : y.val+1=x.val
  · exact .inr (.inl previous)
  have different : x≠y := fun eq=>G.irrefl (eq ▸ edge)
  have audit : ∀ x y : Fin 5,x≠y → x.val+1≠y.val → y.val+1≠x.val →
      ∃ e : Fin 6,chord e=normalized x y := by decide +kernel
  obtain ⟨d,eq⟩ := audit x y different next previous
  refine .inr (.inr ⟨d,(same d).mpr ?_,eq⟩)
  rw [eq]
  by_cases order : x<y
  · simpa [normalized,order] using edge
  simpa [normalized,order] using edge.symm

theorem exclude {V : Type u} [Fintype V] {p δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ) (floor : 1≤surplus) (stock : 14≤δ) (credit : 20≤δ+surplus) (long : 14≤p) (roof : p≤17)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (b c : Exterior P Q apart) (different : b≠c) (i j : Fin 5) (separated : i.val+1 < j.val)
    (bi : G.Adj (Q.vertex i) b.val.val) (bj : G.Adj (Q.vertex j) b.val.val)
    (ci : G.Adj (Q.vertex i) c.val.val) (cj : G.Adj (Q.vertex j) c.val.val) :
    False := by
  classical
  let T := liftOutside P Q apart
  have noLift := ShortWindowDetours.no_lifted_extension P Q apart detour
  have cap (w : Exterior P Q apart) : contacts Q w.val.val≤3 := by
    have bound := BicycleLengthBound.contacts_sparse (GraphPathComponents.outsideGraph G P)
      T noLift w.val w.property
    change 2*contacts Q w.val.val≤6 at bound
    omega
  have differentEnds : i≠j := fun eq=>by rw [eq] at separated;omega
  obtain ⟨optB,passB,_,linksB⟩ := exact_contacts G P Q apart detour b i j differentEnds bi bj (cap b)
  obtain ⟨optC,passC,_,linksC⟩ := exact_contacts G P Q apart detour c i j differentEnds ci cj (cap c)
  obtain ⟨B,tagB⟩ := profiles_exhaust i j separated optB passB
  obtain ⟨C,tagC⟩ := profiles_exhaust i j separated optC passC
  let chords := (Finset.univ : Finset (Fin 6)).filter (fun e=>G.Adj (Q.vertex (chord e).1) (Q.vertex (chord e).2))
  let M : Model := ⟨chords,B,C,decide (G.Adj b.val.val c.val.val)⟩
  have toB (k : Fin 5) : k∈profile B ↔ G.Adj (Q.vertex k) b.val.val := (tagB k).symm.trans (linksB k)
  have toC (k : Fin 5) : k∈profile C ↔ G.Adj (Q.vertex k) c.val.val := (tagC k).symm.trans (linksC k)
  have toQ (e : Fin 6) : e∈M.chords ↔ G.Adj (Q.vertex (chord e).1) (Q.vertex (chord e).2) := by
    change e∈chords ↔ _
    simp [chords]
  have shape : Odd34FourFanData.Shape M := by
    unfold Odd34FourFanData.Shape
    change 2≤(profile B∩profile C).card
    have placed : ({i,j} : Finset (Fin 5))⊆profile B∩profile C := by
      intro k mem
      rcases Finset.mem_insert.mp mem with same|last
      · rw [same]
        exact Finset.mem_inter.mpr ⟨(toB i).mpr bi,(toC i).mpr ci⟩
      rw [Finset.mem_singleton.mp last]
      exact Finset.mem_inter.mpr ⟨(toB j).mpr bj,(toC j).mpr cj⟩
    have count := Finset.card_le_card placed
    simpa [differentEnds] using count
  have localCore (k : Fin 5) : labels b c (Fin.castAdd 2 k)=Q.vertex k := by
    rw [labels,Fin.append_left]
  have tagFive : labels b c 5=b.val.val := by
    change labels b c (Fin.natAdd 5 (0:Fin 2))=b.val.val
    rw [labels,Fin.append_right]
    rfl
  have tagSix : labels b c 6=c.val.val := by
    change labels b c (Fin.natAdd 5 (1:Fin 2))=c.val.val
    rw [labels,Fin.append_right]
    rfl
  have actual (x y : Fin 7) : graph M x y=true ↔ G.Adj (labels b c x) (labels b c y) := by
    refine Fin.addCases (m:=5) (n:=2) ?_ ?_ x
    · intro a
      refine Fin.addCases (m:=5) (n:=2) ?_ ?_ y
      · intro d
        have co (a : Fin 5) : coreOf (q:=4) (Fin.castAdd 2 a)=some a := by
          unfold coreOf
          have small : (Fin.castAdd 2 a).val<5 := a.isLt
          rw [dite_eq_left small]
          rfl
        simp only [graph,co,labels,Fin.append_left]
        exact core_agrees G Q M toQ a d
      intro d
      have options : d=0 ∨ d=1 := by omega
      rcases options with rfl|rfl
      · simpa [graph,coreOf,link,M,localCore,tagFive,tagSix,a.isLt] using toB a
      simpa [graph,coreOf,link,M,localCore,tagFive,tagSix,a.isLt] using toC a
    intro a
    refine Fin.addCases (m:=5) (n:=2) ?_ ?_ y
    · intro d
      have options : a=0 ∨ a=1 := by omega
      rcases options with rfl|rfl
      · simpa [graph,coreOf,link,M,localCore,tagFive,tagSix,d.isLt] using (toB d).trans ⟨fun e=>e.symm,fun e=>e.symm⟩
      simpa [graph,coreOf,link,M,localCore,tagFive,tagSix,d.isLt] using (toC d).trans ⟨fun e=>e.symm,fun e=>e.symm⟩
    intro d
    have options (x : Fin 2) : x=0 ∨ x=1 := by omega
    rcases options a with rfl|rfl <;> rcases options d with rfl|rfl <;>
      simp [graph,coreOf,M,tagFive,tagSix,adj_comm]
  by_cases ends : M.b=2 ∧ M.c=2
  · have optionB : B=2 := ends.1
    have optionC : C=2 := ends.2
    have endpoints (k : Fin 5) : k∈profile (2 : Fin 7) ↔ k=0 ∨ k=4 := by
      revert k
      decide +kernel
    have onlyB (k : Fin 5) : G.Adj (Q.vertex k) b.val.val ↔ k=0 ∨ k=4 := by
      rw [←toB,optionB]
      exact endpoints k
    have onlyC (k : Fin 5) : G.Adj (Q.vertex k) c.val.val ↔ k=0 ∨ k=4 := by
      rw [←toC,optionC]
      exact endpoints k
    have offB : ¬G.Adj (Q.vertex 1) b.val.val := fun e=>(by decide : ¬((1 : Fin 5)=0 ∨ (1 : Fin 5)=4)) ((onlyB 1).1 e)
    have offC : ¬G.Adj (Q.vertex 1) c.val.val := fun e=>(by decide : ¬((1 : Fin 5)=0 ∨ (1 : Fin 5)=4)) ((onlyC 1).1 e)
    have qCap : contacts Q b.val.val≤2 := by
      change Fintype.card {k : Fin 5 // G.Adj b.val.val (Q.vertex k)}≤2
      rw [Fintype.card_subtype]
      have eq : (Finset.univ.filter fun k : Fin 5=>G.Adj b.val.val (Q.vertex k))={0,4} := by
        ext k
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
        exact (G.adj_comm _ _).trans (onlyB k)
      rw [eq]
      decide +kernel
    exact C20FourEndsTransport.exclude G minimum margin floor credit stock long roof P Q apart standard detour
      b c different offB offC qCap M actual (C20FourEndsData.choose M shape ends)
  exact C20FourSparseTransport.exclude G minimum margin credit long (by omega) P Q apart standard detour
    b c different M actual (C22FourSparseData.choose M shape ends)

#print axioms exclude
end Erdos556External.C20FourCases
