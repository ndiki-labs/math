module
import all C26Q5ChordRoutes
import all C32GlobalFanRecruit
import all C32CompleteFiveRoute

namespace Erdos556External.C26PrefixFanRecruit
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

private theorem one_short {V : Type u} {q : Nat} (G : SimpleGraph V) (Q : Path G.Adj (q+1))
    (i j : Fin (q+1)) (ne : i≠j) (missing : ¬G.Adj (Q.vertex i) (Q.vertex j)) :
    contacts Q (Q.vertex i)+1≤q := by
  classical
  let s := ((Finset.univ : Finset (Fin (q+1))).erase i).erase j
  let map : {a : Fin (q+1) // G.Adj (Q.vertex i) (Q.vertex a)} → {a // a∈s} :=
    fun a=>⟨a.val,Finset.mem_erase.mpr ⟨fun same=>missing (same ▸ a.property),Finset.mem_erase.mpr
      ⟨fun same=>G.irrefl (same ▸ a.property),Finset.mem_univ _⟩⟩⟩
  have bound := Fintype.card_le_of_injective map (fun a b e=>Subtype.ext (congrArg (fun x : {a // a∈s}=>x.val) e))
  change contacts Q (Q.vertex i)≤Fintype.card {a // a∈s} at bound
  rw [Fintype.card_coe] at bound
  have inset : j∈(Finset.univ : Finset (Fin (q+1))).erase i :=
    Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ _⟩
  unfold s at bound
  rw [Finset.card_erase_of_mem inset,Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ,Fintype.card_fin] at bound
  have := i.isLt
  have : 0<q := by
    by_contra! small
    have z : q=0 := by omega
    subst q
    exact ne (Fin.ext (by have:=i.isLt;have:=j.isLt;omega))
  omega

theorem recruit {V : Type u} [Fintype V] {p q δ surplus : Nat}
    (low : 5≤q) (high : q≤6) (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ)
    (stock : 19≤δ) (credit : 23≤δ+surplus) (heavy : 42≤2*δ+surplus) (long : 16≤p)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q) :
    ∃ i j : Fin q,i.val+1<j.val ∧
      ∃ b c : Exterior P Q apart,C32GlobalFanRecruit.Witnesses i.castSucc j.castSucc b c := by
  classical
  let Z := Exterior P Q apart
  let u (i : Fin q) := contacts P (Q.vertex i.castSucc)
  let v (i : Fin q) := contacts Q (Q.vertex i.castSucc)
  let line (i : Fin q) (z : Z) := G.Adj (Q.vertex i.castSucc) z.val.val
  let deg (i : Fin q) := Fintype.card {z : Z // line i z}
  let keep (ij : Fin q×Fin q) := decide (ij.1.val + 1 < ij.2.val)
  have permitted (i j : Fin q) (before : i<j) (z : Z) (first : line i z) (second : line j z) :
      keep (i,j)=true := by
    change decide (i.val + 1 < j.val)=true
    apply decide_eq_true
    by_contra! adjacent
    change i.val < j.val at before
    exact ShortWindowDetours.no_lifted_extension P Q apart detour
      (CommonNeighborExtension.consecutive (edge:=outsideEdge P) (fun _ _ edge=>edge.symm)
        (liftOutside P Q apart) z.val z.property i.castSucc j.castSucc
        (by change i.val+1=j.val;omega) first.symm second.symm)
  by_contra missing
  have noRepeat (i j : Fin q) (before : i<j) (z w : Z)
      (iz : line i z) (jz : line j z) (iw : line i w) (jw : line j w) : z=w := by
    by_contra different
    exact missing ⟨i,j,of_decide_eq_true (permitted i j before z iz jz),z,w,different,iz,jz,iw,jw⟩
  have outer := C32SparseFanScore.score (by omega : 0<q) line keep permitted noRepeat
  change (∑ i,deg i)≤Fintype.card Z+Fintype.card {a : Fin q×Fin q // a.1<a.2 ∧ keep a=true} at outer
  have order := split_order G P Q apart
  change Fintype.card V=p+q+2+Fintype.card Z at order
  have onP : (∑ i : Fin q,u i)+(p+q)/(q+1)≤p+q := by
    let T := Q.window (D:=q-1) ⟨0,by omega⟩
    let select (i : Fin q) : Fin (q-1+1) := ⟨i.val,by have := i.isLt;omega⟩
    have once : Function.Injective select := fun i j eq=>Fin.ext (congrArg (fun x : Fin (q-1+1)=>x.val) eq)
    have pay := CroppedUnorderedGapBudget.selected_injective G P T
      (fun a b=>apart a ⟨0+b.val,by have:=b.isLt;omega⟩) standard select once
    have format (i : Fin q) : T.vertex (select i)=Q.vertex i.castSucc := by
      change Q.vertex ⟨0+i.val,_⟩=Q.vertex i.castSucc
      exact congrArg Q.vertex (Fin.ext (by simp))
    simp only [format] at pay
    have same : p+(q-1)+1=p+q := by omega
    simpa only [same] using pay
  have cap (i : Fin q) : v i≤q := contacts_at_vertex_bound (fun _ e=>G.irrefl e) Q i.castSucc
  have onQ : (∑ i : Fin q,v i)≤q*q := by
    simpa using (Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin q))) (fun i _=>cap i))
  have one (i : Fin q) : δ≤u i+v i+deg i := by
    let x : Outside P := ⟨Q.vertex i.castSucc,fun j=>apart j i.castSucc⟩
    have pay := minimum x.val
    rw [ShortWindowDetours.two_path_degree_split G P Q apart x,
      exterior_rows G P Q apart (fun _=>x) 0] at pay
    exact pay
  have total := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin q))) (fun i _=>one i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    Nat.nsmul_eq_mul] at total
  have cases : q=5 ∨ q=6 := by omega
  rcases cases with rfl|rfl
  · let omit02 : Fin 5×Fin 5 := (0,2)
    let omit13 : Fin 5×Fin 5 := (1,3)
    let omit24 : Fin 5×Fin 5 := (2,4)
    let omit14 : Fin 5×Fin 5 := (1,4)
    let filtered (omitted : List (Fin 5×Fin 5)) (ij : Fin 5×Fin 5) : Bool :=
      keep ij && decide (ij∉omitted)
    let Avoids (ij : Fin 5×Fin 5) : Prop := ∀ z : Z,¬(line ij.1 z ∧ line ij.2 z)
    have score (omitted : List (Fin 5×Fin 5)) (safe : ∀ ij∈omitted,Avoids ij) :
        (∑ i,deg i)≤Fintype.card Z+Fintype.card {ij : Fin 5×Fin 5 // ij.1 < ij.2 ∧ filtered omitted ij=true} := by
      apply C32SparseFanScore.score (by decide : 0<5) line (filtered omitted) _ noRepeat
      intro i j before z iz jz
      have outside : (i,j)∉omitted := fun h=>safe _ h z ⟨iz,jz⟩
      change (keep (i,j) && decide ((i,j)∉omitted))=true
      exact Bool.and_eq_true_iff.mpr ⟨permitted i j before z iz jz,decide_eq_true outside⟩
    have early (e : G.Adj (Q.vertex 1) (Q.vertex 3)) : Avoids omit02 := by
      intro z
      exact C26Q5ChordRoutes.avoid02 G P Q apart detour e z
    have late (e : G.Adj (Q.vertex 3) (Q.vertex 5)) : Avoids omit24 := by
      intro z
      exact C26Q5ChordRoutes.avoid24Of35 G P Q apart detour e z
    have left (e : G.Adj (Q.vertex 2) (Q.vertex 4)) : Avoids omit13 := by
      intro z
      exact C26Q5ChordRoutes.avoid13 G P Q apart detour e z
    have right (e : G.Adj (Q.vertex 1) (Q.vertex 3)) : Avoids omit24 := by
      intro z
      exact C26Q5ChordRoutes.avoid24 G P Q apart detour e z
    have last (e : G.Adj (Q.vertex 2) (Q.vertex 4)) (f : G.Adj (Q.vertex 3) (Q.vertex 5)) :
        Avoids omit14 := by
      intro z
      exact C26Q5ChordRoutes.avoid14 G P Q apart detour e f z
    have fewer {i : Fin 5} {j : Fin 6} (separate : i.castSucc≠j)
        (missing : ¬G.Adj (Q.vertex i.castSucc) (Q.vertex j)) : v i≤4 := by
      have h := one_short G Q i.castSucc j separate missing
      change contacts Q (Q.vertex i.castSucc)≤4
      omega
    have enum : (Finset.univ : Finset (Fin 5))={0,1,2,3,4} := by decide
    have expand : (∑ i,v i)=v 0+v 1+v 2+v 3+v 4 := by rw [enum]; simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    by_cases e13 : G.Adj (Q.vertex 1) (Q.vertex 3)
    · by_cases e24 : G.Adj (Q.vertex 2) (Q.vertex 4)
      · by_cases e35 : G.Adj (Q.vertex 3) (Q.vertex 5)
        · have improve := score [omit02,omit13,omit24,omit14] (by
            intro ij mem
            simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
            rcases mem with rfl|rfl|rfl|rfl
            · exact early e13
            · exact left e24
            · exact right e13
            exact last e24 e35)
          have cells : Fintype.card {ij : Fin 5×Fin 5 // ij.1 < ij.2 ∧ filtered [omit02,omit13,omit24,omit14] ij=true}=2 := by decide +kernel
          rw [cells] at improve
          omega
        have small3 := fewer (i:=3) (j:=5) (by decide) e35
        have improve := score [omit02,omit13,omit24] (by
          intro ij mem
          simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
          rcases mem with rfl|rfl|rfl
          · exact early e13
          · exact left e24
          exact right e13)
        have cells : Fintype.card {ij : Fin 5×Fin 5 // ij.1 < ij.2 ∧ filtered [omit02,omit13,omit24] ij=true}=3 := by decide +kernel
        rw [cells] at improve
        have cutSum : (∑ i,v i)≤24 := by rw [expand];have := cap 0;have := cap 1;have := cap 2;have := cap 4;omega
        omega
      have small2 := fewer (i:=2) (j:=4) (by decide) e24
      have small4 := fewer (i:=4) (j:=2) (by decide) (fun h=>e24 h.symm)
      have improve := score [omit02,omit24] (by
        intro ij mem
        simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with rfl|rfl
        · exact early e13
        exact right e13)
      have cells : Fintype.card {ij : Fin 5×Fin 5 // ij.1 < ij.2 ∧ filtered [omit02,omit24] ij=true}=4 := by decide +kernel
      rw [cells] at improve
      have cutSum : (∑ i,v i)≤23 := by rw [expand];have := cap 0;have := cap 1;have := cap 3;omega
      omega
    have small1 := fewer (i:=1) (j:=3) (by decide) e13
    have small3 := fewer (i:=3) (j:=1) (by decide) (fun h=>e13 h.symm)
    by_cases e24 : G.Adj (Q.vertex 2) (Q.vertex 4)
    · by_cases e35 : G.Adj (Q.vertex 3) (Q.vertex 5)
      · have improve := score [omit13,omit24] (by
          intro ij mem
          simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
          rcases mem with rfl|rfl
          · exact left e24
          exact late e35)
        have cells : Fintype.card {ij : Fin 5×Fin 5 // ij.1 < ij.2 ∧ filtered [omit13,omit24] ij=true}=4 := by decide +kernel
        rw [cells] at improve
        have cutSum : (∑ i,v i)≤23 := by rw [expand];have := cap 0;have := cap 2;have := cap 4;omega
        omega
      have improve := score [omit13] (by intro ij mem; rw [List.mem_singleton.mp mem]; exact left e24)
      have cells : Fintype.card {ij : Fin 5×Fin 5 // ij.1 < ij.2 ∧ filtered [omit13] ij=true}=5 := by decide +kernel
      rw [cells] at improve
      let support := {i : Fin 6 // i≠1 ∧ i≠3 ∧ i≠5}
      let inclusion (i : {i : Fin 6 // G.Adj (Q.vertex 3) (Q.vertex i)}) : support :=
        ⟨i.val, fun eq=>e13 (eq ▸ i.property).symm,
          fun eq=>G.irrefl (eq ▸ i.property), fun eq=>e35 (eq ▸ i.property)⟩
      have capacity : Fintype.card support=3 := by decide +kernel
      have counts := Fintype.card_le_of_injective inclusion
        (fun x y equal=>Subtype.ext (congrArg (fun w : support=>w.val) equal))
      have small3' : v 3≤3 := by
        change Fintype.card {i : Fin 6 // G.Adj (Q.vertex 3) (Q.vertex i)}≤3
        exact counts.trans_eq capacity
      have cutSum : (∑ i,v i)≤22 := by rw [expand];have := cap 0;have := cap 2;have := cap 4;omega
      omega
    have small2 := fewer (i:=2) (j:=4) (by decide) e24
    have small4 := fewer (i:=4) (j:=2) (by decide) (fun h=>e24 h.symm)
    have cutSum : (∑ i,v i)≤21 := by rw [expand];have := cap 0;omega
    have cells : Fintype.card {ij : Fin 5×Fin 5 // ij.1 < ij.2 ∧ keep ij=true}=6 := by decide +kernel
    rw [cells] at outer
    omega
  have cardKeep : Fintype.card {a : Fin 6×Fin 6 // a.1<a.2 ∧ keep a=true}=10 := by decide +kernel
  rw [cardKeep] at outer
  omega

#print axioms recruit
end Erdos556External.C26PrefixFanRecruit
