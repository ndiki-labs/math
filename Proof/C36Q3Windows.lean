module
import all C36Q3WindowData
import all Erdos556External.Even47DetourIncidence

namespace Erdos556External.C36Q3Windows
open SimpleGraph Erdos556.OddWindows PathExtension
open PathDoubleSweep (contacts)
open Odd29BlockPartition Odd29ContactRoutes Odd29ContactBlocks C36Q3WindowData
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000
universe u

def Full {V : Type u} {p : Nat} (G : SimpleGraph V) (P : Path G.Adj (p+1)) (Q : Path G.Adj 4)
    (i : Fin (p+1)) : Prop := ∀ r,G.Adj (Q.vertex r) (P.vertex i)

private theorem row_id (mode : Fin 4) : (roads mode).rows=id := by fin_cases mode <;> rfl

theorem physical {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 4) (mode : Fin 4)
    (a : mode≠2 → G.Adj (Q.vertex 0) (Q.vertex 2))
    (b : mode≠1 → G.Adj (Q.vertex 0) (Q.vertex 3))
    (c : mode≠0 → G.Adj (Q.vertex 1) (Q.vertex 3)) :
    ∀ i j,adjacency (roads mode).edges i j → G.Adj (Q.vertex i) (Q.vertex j) := by
  have directed (i j : Fin 4) (known : (i,j)∈(roads mode).edges) : G.Adj (Q.vertex i) (Q.vertex j) := by
    fin_cases mode
    · change (i,j)∈[(0, 1), (1, 2), (2, 3), (0, 2), (0, 3)] at known
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at known
      rcases known with h|h|h|h|h
      · rcases h with ⟨rfl,rfl⟩
        exact Q.step 0
      · rcases h with ⟨rfl,rfl⟩
        exact Q.step 1
      · rcases h with ⟨rfl,rfl⟩
        exact Q.step 2
      · rcases h with ⟨rfl,rfl⟩
        exact a (by decide)
      rcases h with ⟨rfl,rfl⟩
      exact b (by decide)
    · change (i,j)∈[(0, 1), (1, 2), (2, 3), (0, 2), (1, 3)] at known
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at known
      rcases known with h|h|h|h|h
      · rcases h with ⟨rfl,rfl⟩
        exact Q.step 0
      · rcases h with ⟨rfl,rfl⟩
        exact Q.step 1
      · rcases h with ⟨rfl,rfl⟩
        exact Q.step 2
      · rcases h with ⟨rfl,rfl⟩
        exact a (by decide)
      rcases h with ⟨rfl,rfl⟩
      exact c (by decide)
    · change (i,j)∈[(0, 1), (1, 2), (2, 3), (0, 3), (1, 3)] at known
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at known
      rcases known with h|h|h|h|h
      · rcases h with ⟨rfl,rfl⟩
        exact Q.step 0
      · rcases h with ⟨rfl,rfl⟩
        exact Q.step 1
      · rcases h with ⟨rfl,rfl⟩
        exact Q.step 2
      · rcases h with ⟨rfl,rfl⟩
        exact b (by decide)
      rcases h with ⟨rfl,rfl⟩
      exact c (by decide)
    · change (i,j)∈[(0, 1), (1, 2), (2, 3), (0, 2), (0, 3), (1, 3)] at known
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at known
      rcases known with h|h|h|h|h|h
      · rcases h with ⟨rfl,rfl⟩
        exact Q.step 0
      · rcases h with ⟨rfl,rfl⟩
        exact Q.step 1
      · rcases h with ⟨rfl,rfl⟩
        exact Q.step 2
      · rcases h with ⟨rfl,rfl⟩
        exact a (by decide)
      · rcases h with ⟨rfl,rfl⟩
        exact b (by decide)
      rcases h with ⟨rfl,rfl⟩
      exact c (by decide)
  intro i j edge
  exact edge.elim (directed i j) (fun reverse=>(directed j i reverse).symm)

theorem cap_window {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬Extends P) (mode : Fin 4)
    (edges : ∀ i j,adjacency (roads mode).edges i j → G.Adj (Q.vertex i) (Q.vertex j)) (start : Nat) :
    (block G P Q.vertex start 5).card≤4 := by
  simpa only [row_id,Function.comp_id] using local_bound G P (roads mode) Q.vertex Q.injective apart
    edges absent (valid mode) (cap mode) start

private theorem block_forbidden {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬Extends P) (mode : Fin 4)
    (edges : ∀ i j,adjacency (roads mode).edges i j → G.Adj (Q.vertex i) (Q.vertex j)) :
    ∀ a b (i j : Fin (p+1)),i.val<j.val → j.val-i.val<5 →
      (roads mode).conflict a b (j.val-i.val)=true →
      ¬(G.Adj (Q.vertex a) (P.vertex i) ∧ G.Adj (Q.vertex b) (P.vertex j)) := by
  intro a b i j order length hit
  simpa only [row_id,id] using blocked G P (roads mode) (valid mode) Q.vertex Q.injective apart
    edges absent a b i j order length hit

private theorem near_one (mode : Fin 4) :
    ∀ a b c : Fin 4,a≠b →
      ((roads mode).conflict a c 1=true ∨ (roads mode).conflict b c 1=true) := by
  fin_cases mode <;> decide +kernel

theorem not_adjacent_heavy {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬Extends P) (mode : Fin 4)
    (edges : ∀ i j,adjacency (roads mode).edges i j → G.Adj (Q.vertex i) (Q.vertex j))
    (i j : Fin (p+1)) (step : i.val+1=j.val) (a b c : Fin 4) (distinct : a≠b)
    (contactA : G.Adj (Q.vertex a) (P.vertex i)) (contactB : G.Adj (Q.vertex b) (P.vertex i))
    (contactC : G.Adj (Q.vertex c) (P.vertex j)) : False := by
  have gap : j.val-i.val=1 := by omega
  have forbidden := block_forbidden G P Q apart absent mode edges
  rcases near_one mode a b c distinct with first|second
  · exact forbidden a c i j (by omega) (by omega) (gap.symm ▸ first) ⟨contactA,contactC⟩
  exact forbidden b c i j (by omega) (by omega) (gap.symm ▸ second) ⟨contactB,contactC⟩

theorem full_or_ends {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬Extends P) (mode : Fin 4)
    (edges : ∀ i j,adjacency (roads mode).edges i j → G.Adj (Q.vertex i) (Q.vertex j))
    (start : Nat) (count : (block G P Q.vertex start 5).card=4) :
    (∃ i : Fin (p+1),start ≤ i.val ∧ i.val < start+5 ∧ Full G P Q i) ∨
    (mode≠3 ∧ ∃ (i j : Fin (p+1)) (a b : Fin 4),i.val=start ∧ j.val=start+4 ∧ a≠b ∧
      G.Adj (Q.vertex a) (P.vertex i) ∧ G.Adj (Q.vertex b) (P.vertex i) ∧
      G.Adj (Q.vertex a) (P.vertex j) ∧ G.Adj (Q.vertex b) (P.vertex j)) := by
  classical
  let width := 5
  let rule := (roads mode).conflict
  let W := Q.vertex
  have blocked := block_forbidden G P Q apart absent mode edges
  let D := (Finset.univ : Finset (Fin 4×Fin (p+1))).filter
    (fun u=>start≤u.2.val ∧ u.2.val<start+width ∧ G.Adj (W u.1) (P.vertex u.2))
  let map (u : {u // u∈D}) : Label width :=
    ⟨u.val.1,⟨u.val.2.val-start,by
      have ready := (Finset.mem_filter.mp u.property).2
      omega⟩⟩
  have once : Function.Injective map := by
    intro u v equal
    have first := congrArg Prod.fst equal
    have second := congrArg (fun w : Label width=>w.2.val) equal
    have uu := (Finset.mem_filter.mp u.property).2
    have vv := (Finset.mem_filter.mp v.property).2
    change u.val.2.val-start=v.val.2.val-start at second
    exact Subtype.ext (Prod.ext first (Fin.ext (by omega)))
  let footprint := Finset.univ.map ⟨map,once⟩
  have noConflict (u v : {u // u∈D}) : near rule (map u) (map v)=true := by
    have uu := (Finset.mem_filter.mp u.property).2
    have vv := (Finset.mem_filter.mp v.property).2
    unfold near
    split
    · rename_i early
      change u.val.2.val-start<v.val.2.val-start at early
      have none : ¬rule u.val.1 v.val.1
          (v.val.2.val-start-(u.val.2.val-start))=true := by
        intro yes
        have gap : v.val.2.val-start-(u.val.2.val-start)=v.val.2.val-u.val.2.val := by omega
        exact blocked u.val.1 v.val.1 u.val.2 v.val.2 (by omega) (by omega) (by simpa only [gap] using yes)
          ⟨uu.2.2,vv.2.2⟩
      simp [map,Bool.eq_false_of_not_eq_true none]
    split
    · rename_i early
      change v.val.2.val-start<u.val.2.val-start at early
      have none : ¬rule v.val.1 u.val.1
          (u.val.2.val-start-(v.val.2.val-start))=true := by
        intro yes
        have gap : u.val.2.val-start-(v.val.2.val-start)=u.val.2.val-v.val.2.val := by omega
        exact blocked v.val.1 u.val.1 v.val.2 u.val.2 (by omega) (by omega) (by simpa only [gap] using yes)
          ⟨vv.2.2,uu.2.2⟩
      simp [map,Bool.eq_false_of_not_eq_true none]
    rfl
  have cardFoot : footprint.card=4 := by
    have exactCount : footprint.card=D.card := by simp [footprint]
    rw [exactCount]
    exact count
  let selected := (labels 5).filter (fun a=>decide (a∈footprint))
  have covers (a : Label 5) : a∈labels 5 := by
    apply List.mem_flatMap.mpr
    exact ⟨a.1,List.mem_finRange _,List.mem_map.mpr ⟨a.2,List.mem_finRange _,Prod.ext rfl rfl⟩⟩
  have finite : selected.toFinset=footprint := by
    ext a
    simp [selected,covers]
  have nodupLabels : (labels 5).Nodup := by decide +kernel
  have onceSelected : selected.Nodup := nodupLabels.filter _
  have length : selected.length=4 := by
    rw [←List.toFinset_card_of_nodup onceSelected,finite,cardFoot]
  have legal : selected.Pairwise (fun a b=>near rule a b=true) := by
    apply (List.nodup_iff_pairwise_ne.mp onceSelected).imp_of_mem
    intro a b ma mb _
    have ha : a∈footprint := by rw [←finite];exact List.mem_toFinset.mpr ma
    have hb : b∈footprint := by rw [←finite];exact List.mem_toFinset.mpr mb
    obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hb
    exact noConflict u v
  have listed := select_of_sublist selected (labels 5) (List.filter_sublist)
  rw [length] at listed
  have classified : footprintClass mode selected :=
    class_of_bool ((of_decide_eq_true (List.all_eq_true.mp (classification mode) selected listed)) legal)
  have contact (r : Fin 4) (c : Fin 5) (mem : (r,c)∈selected) :
      ∃ i : Fin (p+1),i.val=start+c.val ∧ G.Adj (Q.vertex r) (P.vertex i) := by
    have on : (r,c)∈footprint := by rw [←finite];exact List.mem_toFinset.mpr mem
    obtain ⟨u,_,physicalMap⟩ := Finset.mem_map.mp on
    have first := congrArg Prod.fst physicalMap
    have second := congrArg (fun v : Label 5=>v.2.val) physicalMap
    change u.val.1=r at first
    change u.val.2.val-start=c.val at second
    have range := (Finset.mem_filter.mp u.property).2
    refine ⟨u.val.2,by omega,?_⟩
    exact first ▸ range.2.2
  rcases classified with ⟨c,full⟩|⟨different,a,b,distinct,a0,b0,a4,b4⟩
  · obtain ⟨i,at0,_⟩ := contact 0 c (full 0)
    refine Or.inl ⟨i,by omega,by have h:=c.isLt;omega,?_⟩
    intro r
    obtain ⟨j,atR,edge⟩ := contact r c (full r)
    have equal : i=j := Fin.ext (by omega)
    exact equal.symm ▸ edge
  obtain ⟨i,il,ai⟩ := contact a 0 a0
  obtain ⟨i',il',bi⟩ := contact b 0 b0
  obtain ⟨j,jl,aj⟩ := contact a 4 a4
  obtain ⟨j',jl',bj⟩ := contact b 4 b4
  have ei : i=i' := Fin.ext (by omega)
  have ej : j=j' := Fin.ext (by omega)
  exact Or.inr ⟨different,i,j,a,b,by simpa [il],by simpa [jl],distinct,ai,ei.symm ▸ bi,aj,ej.symm ▸ bj⟩

#print axioms full_or_ends
end Erdos556External.C36Q3Windows
