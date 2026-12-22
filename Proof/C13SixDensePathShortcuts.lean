module
import all C13ColourSixMarkedFourToSevenFrontier

/-! Christian Hissibini, private. In a dense light exterior, shorten a
prescribed path of at least four edges to one of four through eight edges. -/
namespace Erdos556External.C13SixDensePathShortcuts

open RamseyC12 C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13CliqueTenRowLedger (row directed_rows)
open C13PartitionEdgeLedger (directed symmetric)
open C13SixThirtyFastArithmetic (fastCap fastCap_exact)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

variable {n k : Nat} {G : Graph n} {S : Finset (Fin n)} {x y : Fin n}

private theorem shortcut (P : On (relation G) k x y (↑S : Set (Fin n)))
    {i j : Fin (k+1)} (before : i.val<j.val)
    (edge : G.adj (P.path.vertex i) (P.path.vertex j)=true) :
    Nonempty (On (relation G) (i.val+1+(k-j.val)) x y (↑S : Set (Fin n))) := by
  let A := segment P.path 0 i (Nat.zero_le _)
  let B := segment P.path j (Fin.last k) (Nat.le_of_lt_succ j.isLt)
  let Q := connect A B (disjoint P.path 0 i j (Fin.last k) before) edge
  let F := Q.path.reframe P.path.first P.path.last
  have inside (z : Fin (i.val+1+(k-j.val)+1)) : F.vertex z∈S := by
    rcases Q.contained z with ⟨v,_,_,hv⟩ | ⟨v,_,_,hv⟩ <;> exact hv ▸ P.contained v
  exact ⟨⟨F,inside⟩⟩

private theorem detour (P : On (relation G) k x y (↑S : Set (Fin n)))
    {i j : Fin (k+1)} (before : i.val<j.val) {z : Fin n} (hz : z∈S)
    (fresh : z∉Set.range P.path.vertex)
    (left : G.adj (P.path.vertex i) z=true) (right : G.adj z (P.path.vertex j)=true) :
    Nonempty (On (relation G) (i.val+1+1+(k-j.val)) x y (↑S : Set (Fin n))) := by
  let A := segment P.path 0 i (Nat.zero_le _)
  let B := segment P.path j (Fin.last k) (Nat.le_of_lt_succ j.isLt)
  let middle : On (relation G) 0 z z {z} := ⟨RamseyC9.Graph.SimplePath.single _ z,fun _=>rfl⟩
  have avoidA : Disjoint (Interval P.path 0 i) ({z} : Set (Fin n)) := by
    apply Set.disjoint_left.mpr
    intro w hw eq
    obtain ⟨t,_,_,ht⟩ := hw
    exact fresh ⟨t,ht.trans eq⟩
  have avoidB : Disjoint ((Interval P.path 0 i)∪({z} : Set (Fin n))) (Interval P.path j (Fin.last k)) := by
    apply Set.disjoint_left.mpr
    intro w hw hB
    rcases hw with hA|eq
    · exact Set.disjoint_left.mp (disjoint P.path 0 i j (Fin.last k) before) hA hB
    obtain ⟨t,_,_,ht⟩ := hB
    exact fresh ⟨t,ht.trans eq⟩
  let U := connect A middle avoidA left
  let Q := connect U B avoidB right
  let F := Q.path.reframe P.path.first P.path.last
  have inside (i : Fin (i.val+1+1+(k-j.val)+1)) : F.vertex i∈S := by
    rcases Q.contained i with (⟨t,_,_,ht⟩|eq)|⟨t,_,_,ht⟩
    · exact ht ▸ P.contained t
    · exact (show F.vertex i=z from eq).symm ▸ hz
    exact ht ▸ P.contained t
  exact ⟨⟨F,inside⟩⟩

private def permitted (k : Nat) (p : Fin (k+1) × Fin (k+1)) : Bool :=
  decide (p.2.val-p.1.val=1 ∨ k-2≤p.2.val-p.1.val)

private theorem allowed_count : ∀ k : Fin 27,9≤k.val →
    ((RamseyC9.edgePairs (k.val+1)).filter (permitted k.val)).length≤k.val+6 := by decide +kernel

private theorem four_impossible (k a b c d : Nat) (long : 9≤k) (last : d≤k)
    (ab : a<b) (bc : b<c) (cd : c<d)
    (ac : c-a≤2 ∨ k-1≤c-a) (ad : d-a≤2 ∨ k-1≤d-a)
    (bd : d-b≤2 ∨ k-1≤d-b) (bc' : c-b≤2 ∨ k-1≤c-b)
    (ab' : b-a≤2 ∨ k-1≤b-a) (cd' : d-c≤2 ∨ k-1≤d-c) : False := by omega

private theorem minimum {m : Nat} (A : Finset (Fin m)) (pos : 0<A.card) :
    ∃ i∈A,∀ j∈A.erase i,i.val<j.val := by
  classical
  let i := A.min' (Finset.card_pos.mp pos)
  refine ⟨i,Finset.min'_mem _ _,?_⟩
  intro j hj
  obtain ⟨different,member⟩ := Finset.mem_erase.mp hj
  have order : i≤j := Finset.min'_le A j member
  exact lt_of_le_of_ne order (fun eq=>different (Fin.ext eq).symm)

private theorem filter_le {α : Type} (L : List α) (p q : α→Bool)
    (safe : ∀ x∈L,p x=true→q x=true) : (L.filter p).length≤(L.filter q).length := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have prior := ih (fun y h=>safe y (List.mem_cons_of_mem _ h))
    by_cases px : p x=true
    · have qx := safe x (by simp) px
      simpa [px,qx] using prior
    by_cases qx : q x=true
    · simp [px,qx]
      omega
    simpa [px,qx] using prior

def threshold (s : Nat) : Nat :=
  if s≤23 then 121 else if s=24 then 126 else if s=25 then 133 else if s=26 then 140 else 147

private theorem table : ∀ s : Fin 28,∀ k : Fin 27,9≤k.val→k.val+1≤s.val→
    k.val+6+3*(s.val-(k.val+1))+fastCap (s.val-(k.val+1))≤threshold s.val := by decide +kernel

theorem shorten (G : Graph n) (S : Finset (Fin n)) (size : S.card≤27) (avoid : ¬G.ContainsCycle 13)
    (density : threshold S.card<G.edgeCountIn S.toList) {x y : Fin n}
    (existing : ∃ k,4≤k ∧ Nonempty (On (relation G) k x y (↑S : Set (Fin n)))) :
    ∃ k,4≤k ∧ k≤8 ∧ Nonempty (On (relation G) k x y (↑S : Set (Fin n))) := by
  classical
  let k := Nat.find existing
  obtain ⟨low,⟨P⟩⟩ := Nat.find_spec existing
  have least (l : Nat) (fit : 4≤l)
      (path : Nonempty (On (relation G) l x y (↑S : Set (Fin n)))) : k≤l :=
    Nat.find_min' existing ⟨fit,path⟩
  by_cases short : k≤8
  · exact ⟨k,low,short,⟨P⟩⟩
  have long : 9≤k := by omega
  let f : Fin (k+1) ↪ Fin n := ⟨P.path.vertex,P.path.injective⟩
  let A := Finset.univ.map f
  let R := S\A
  have sub : A⊆S := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hz
    exact P.contained i
  have count : A.card=k+1 := by simp [A]
  have fit := Finset.card_le_card sub
  rw [count] at fit
  have rSize : R.card=S.card-(k+1) := by rw [Finset.card_sdiff_of_subset sub,count]
  have apart : Disjoint A R := Finset.disjoint_left.mpr (fun _ a b=>(Finset.mem_sdiff.mp b).2 a)
  have union : A∪R=S := Finset.union_sdiff_of_subset sub
  have pathEdges : G.edgeCountIn A.toList≤k+6 := by
    let F := G.induced f f.injective
    have perm : ((List.finRange (k+1)).map f).Perm A.toList := by
      apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map f.injective) A.nodup_toList).mpr
      simp [A]
    have same := G.edgeCountIn_induced f f.injective (List.finRange (k+1))
    rw [Graph.edgeCountIn_finRange,G.edgeCountIn_perm perm] at same
    rw [←same]
    change ((RamseyC9.edgePairs (k+1)).filter (fun p=>F.adj p.1 p.2)).length≤k+6
    have within := filter_le (RamseyC9.edgePairs (k+1))
      (fun p=>F.adj p.1 p.2) (permitted k) (fun p hp hed=>by
        have order := RamseyC9.edgePairs_lt_of_mem hp
        change p.1.val<p.2.val at order
        apply decide_eq_true
        by_contra! no
        have path := shortcut P (i:=p.1) (j:=p.2) order hed
        have fail := least _ (by have := p.2.isLt;omega) path
        omega)
    exact within.trans (allowed_count ⟨k,by omega⟩ long)
  have row_bound (z : Fin n) (hz : z∈R) : (row G A z).card≤3 := by
    let I := (Finset.univ : Finset (Fin (k+1))).filter (fun i=>G.adj z (f i)=true)
    have image : I.map f=row G A z := by
      ext v
      change v∈I.map f↔v∈A.filter (fun u=>G.adj z u=true)
      simp [I,A,Finset.mem_map,Finset.mem_filter, ]
      constructor
      · rintro ⟨i,h,rfl⟩
        exact ⟨⟨i,rfl⟩,h⟩
      rintro ⟨⟨i,rfl⟩,hi⟩
      exact ⟨i,hi,rfl⟩
    rw [←image,Finset.card_map]
    have fresh : z∉Set.range P.path.vertex := by
      rintro ⟨i,rfl⟩
      exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    have safe {i j : Fin (k+1)} (hi : i∈I) (hj : j∈I) (order : i.val<j.val) :
        j.val-i.val≤2 ∨ k-1≤j.val-i.val := by
      by_contra! bad
      have first := (Finset.mem_filter.mp hi).2
      have last := (Finset.mem_filter.mp hj).2
      have path := detour P order (Finset.mem_sdiff.mp hz).1 fresh ((G.symm _ _).trans first) last
      have fail := least _ (by have := j.isLt;omega) path
      omega
    by_contra! tooMany
    obtain ⟨a,ha,afterA⟩ := minimum I (by omega)
    have aCount := Finset.card_erase_add_one ha
    obtain ⟨b,hb,afterB⟩ := minimum (I.erase a) (by omega)
    have bCount := Finset.card_erase_add_one hb
    obtain ⟨c,hc,afterC⟩ := minimum ((I.erase a).erase b) (by omega)
    have cCount := Finset.card_erase_add_one hc
    obtain ⟨d,hd⟩ := Finset.card_pos.mp (show 0<(((I.erase a).erase b).erase c).card by omega)
    have hc' := (Finset.mem_erase.mp hc).2
    have hd' := (Finset.mem_erase.mp hd).2
    have hd'' := (Finset.mem_erase.mp hd').2
    have bI := (Finset.mem_erase.mp hb).2
    have cI := (Finset.mem_erase.mp hc').2
    have dI := (Finset.mem_erase.mp hd'').2
    exact four_impossible k a.val b.val c.val d.val long (by have := d.isLt;omega)
      (afterA b hb) (afterB c hc) (afterC d hd)
      (safe ha cI (afterA c hc')) (safe ha dI (afterA d hd'')) (safe bI dI (afterB d hd'))
      (safe bI cI (afterB c hc)) (safe ha bI (afterA b hb)) (safe cI dI (afterC d hd))
  have cut : directed G A R≤3*R.card := by
    rw [symmetric G A R,directed_rows]
    have bound := Finset.sum_le_sum (s:=R) row_bound
    rwa [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at bound
  have exterior := C13CliqueSixRemainder.paid G R (by omega) avoid
  have cap := fastCap_exact ⟨R.card,by omega⟩
  change C13CliqueSixRemainder.cap R.card=fastCap R.card at cap
  rw [cap] at exterior
  have sum := (liveEdgeSplit%) G A R apart
  rw [union] at sum
  have upper := table ⟨S.card,by omega⟩ ⟨k,by omega⟩ long fit
  change k+6+3*(S.card-(k+1))+fastCap (S.card-(k+1))≤threshold S.card at upper
  rw [←rSize] at upper
  omega

#print axioms shorten
end Erdos556External.C13SixDensePathShortcuts

