module
import all Odd29BlockPartition
import all C32Q3SortedChoose

namespace Erdos556External.C32Q3Tiles

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open Odd29BlockPartition Odd29ContactRoutes Odd29ContactBlocks
open PathDoubleSweep (contacts)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

structure Tile where
  width : Nat
  quota : Nat
  removed : List (Fin 4 × Nat) := []

def start (tiles : List Tile) (i : Nat) : Nat :=
  ((tiles.take i).map Tile.width).sum

private theorem locate (tiles : List Tile) (x : Nat)
    (inside : x < (tiles.map Tile.width).sum) :
    ∃ i : Fin tiles.length,start tiles i.val ≤ x ∧
      x < start tiles i.val+tiles[i].width := by
  induction tiles generalizing x with
  | nil => simp at inside
  | cons t tail ih =>
    by_cases before : x < t.width
    · exact ⟨0,by simpa [start] using before⟩
    have after : x-t.width < (tail.map Tile.width).sum := by
      simp only [List.map_cons,List.sum_cons] at inside
      omega
    obtain ⟨i,lo,hi⟩ := ih (x-t.width) after
    refine ⟨i.succ,?_,?_⟩
    · change t.width+start tail i.val ≤ x
      omega
    change x < t.width+start tail i.val+tail[i].width
    omega

private theorem quota_eq (tiles : List Tile) :
    (∑ i : Fin tiles.length,tiles[i].quota)=(tiles.map Tile.quota).sum := by
  induction tiles with
  | nil => simp
  | cons t tail ih =>
    let succ : Fin tail.length ↪ Fin (tail.length+1) :=
      ⟨Fin.succ,fun a b same=>Fin.ext (by
        have vals : a.val+1=b.val+1:=congrArg Fin.val same
        omega)⟩
    have univ : (Finset.univ : Finset (Fin (tail.length+1)))=
        insert 0 ((Finset.univ : Finset (Fin tail.length)).map succ) := by
      ext i
      simp only [Finset.mem_univ,true_iff,Finset.mem_insert,Finset.mem_map]
      refine Fin.cases (by exact Or.inl rfl) (fun j=>Or.inr ⟨j,True.intro,rfl⟩) i
    have fresh : (0 : Fin (tail.length+1))∉(Finset.univ : Finset (Fin tail.length)).map succ := by
      intro hit
      obtain ⟨j,_,same⟩ := Finset.mem_map.mp hit
      have vals : j.val+1=0 := congrArg Fin.val same
      omega
    change (∑ i : Fin (tail.length+1),(t::tail)[i].quota)=((t::tail).map Tile.quota).sum
    rw [univ,Finset.sum_insert fresh,Finset.sum_map]
    change t.quota+(∑ i : Fin tail.length,tail[i].quota)=t.quota+(tail.map Tile.quota).sum
    rw [ih]

theorem count {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (W : Fin 4→V) (tiles : List Tile)
    (width : p+1≤(tiles.map Tile.width).sum)
    (localBound : ∀ i : Fin tiles.length,
      (block G P W (start tiles i.val) tiles[i].width).card ≤ tiles[i].quota) :
    (∑ r : Fin 4,contacts P (W r))≤(tiles.map Tile.quota).sum := by
  rw [←quota_eq]
  apply contact_sum G P W (start tiles ∘ Fin.val) (fun i : Fin tiles.length=>tiles[i].width)
    (fun i=>tiles[i].quota) ?_ localBound
  intro i
  exact locate tiles i.val (i.isLt.trans_le width)

private def candidate (tile : Tile) : List (Label tile.width) :=
  (labels tile.width).filter (fun u=>!tile.removed.contains (u.1,u.2.val))

def checked {m : Nat} (S : Roads m) (tile : Tile) : Bool :=
  !C32Q3SortedChoose.possible S.conflict (tile.quota+1) (candidate tile)

theorem local_bound {V : Type u} {p m : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (S : Roads m) (label : Fin m → V)
    (once : Function.Injective label) (away : ∀ i a,P.vertex i≠label a)
    (normal : ∀ a b,adjacency S.edges a b → G.Adj (label a) (label b))
    (absent : ¬Extends P) (base : Nat) (tile : Tile)
    (valid : S.Valid tile.width) (certificate : checked S tile=true)
    (notRemoved : ∀ (r : Fin 4) (i : Fin (p+1)), base ≤ i.val → i.val < base+tile.width →
      (r,i.val-base)∈tile.removed → ¬G.Adj (label (S.rows r)) (P.vertex i)) :
    (block G P (label ∘ S.rows) base tile.width).card ≤ tile.quota := by
  classical
  let members := block G P (label ∘ S.rows) base tile.width
  have facts (u : Fin 4 × Fin (p+1)) (hu : u∈members) :
      base ≤ u.2.val ∧ u.2.val < base+tile.width ∧ G.Adj (label (S.rows u.1)) (P.vertex u.2) :=
    (Finset.mem_filter.mp hu).2
  let place (u : {u // u∈members}) : Label tile.width :=
    ⟨u.val.1,⟨u.val.2.val-base,by have h:=facts _ u.property;omega⟩⟩
  have inject : Function.Injective place := by
    intro x y e
    have hx := (facts _ x.property).1
    have hy := (facts _ y.property).1
    have row : x.val.1=y.val.1 := congrArg (fun v : Label tile.width=>v.1) e
    exact Subtype.ext (Prod.ext row (Fin.ext (by
      have h : x.val.2.val-base=y.val.2.val-base := congrArg (fun a=>a.2.val) e
      omega)))
  let image := Finset.univ.map ⟨place,inject⟩
  have hp (u : {u // u∈members}) : place u∈candidate tile := by
    have ready := facts _ u.property
    have good := notRemoved u.val.1 u.val.2 ready.1 ready.2.1
    have notRemoved' : ((place u).1,(place u).2.val) ∉ tile.removed := fun hit=>good hit ready.2.2
    apply List.mem_filter.mpr
    constructor
    · apply List.mem_flatMap.mpr
      exact ⟨(place u).1,List.mem_finRange _,List.mem_map.mpr
        ⟨(place u).2,List.mem_finRange _,Prod.ext rfl rfl⟩⟩
    · simp only [Bool.not_eq_true',List.contains_eq_mem]
      simpa using notRemoved'
  have compatible (u v : {u // u∈members}) : near S.conflict (place u) (place v)=true := by
    have uInfo := facts _ u.property
    have vInfo := facts _ v.property
    unfold near
    split
    · rename_i order
      change u.val.2.val-base < v.val.2.val-base at order
      have gap : v.val.2.val-base-(u.val.2.val-base)=v.val.2.val-u.val.2.val := by omega
      have no : S.conflict u.val.1 v.val.1 (v.val.2.val-u.val.2.val)≠true := by
        intro yes
        exact blocked G P S valid label once away normal absent u.val.1 v.val.1 u.val.2 v.val.2
          (by omega) (by omega) yes ⟨uInfo.2.2,vInfo.2.2⟩
      simp [place,gap,Bool.eq_false_of_not_eq_true no]
    split
    · rename_i order
      change v.val.2.val-base < u.val.2.val-base at order
      have gap : u.val.2.val-base-(v.val.2.val-base)=u.val.2.val-v.val.2.val := by omega
      have no : S.conflict v.val.1 u.val.1 (u.val.2.val-v.val.2.val)≠true := by
        intro yes
        exact blocked G P S valid label once away normal absent v.val.1 u.val.1 v.val.2 u.val.2
          (by omega) (by omega) yes ⟨vInfo.2.2,uInfo.2.2⟩
      simp [place,gap,Bool.eq_false_of_not_eq_true no]
    rfl
  have size : image.card=members.card := by simp [image]
  by_contra! extra
  change tile.quota < members.card at extra
  obtain ⟨F,sub,card⟩ := Finset.exists_subset_card_eq (n:=tile.quota+1) (s:=image) (by omega)
  have trueChoice := C32Q3SortedChoose.succeeds S.conflict (candidate tile) F
    (fun a ha=>by
      obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp (sub ha)
      exact hp u)
    (fun a ha b hb _=>by
      obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp (sub ha)
      obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp (sub hb)
      exact compatible u v)
  rw [card] at trueChoice
  unfold checked at certificate
  rw [trueChoice] at certificate
  contradiction

end Erdos556External.C32Q3Tiles
