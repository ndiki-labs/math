module
import all C32Q3BareKeep
namespace Erdos556External.C18CycleBound
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Odd35LocalRoute
open Odd29ContactRoutes 
open PathDoubleSweep (contacts)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
universe u

def gap (x y : Nat) := x-y+(y-x)

def mask (r s : Fin 5) : Nat :=
  let d:=gap r.val s.val
  if d=0 then 2 else if d=1 ∨ d=4 then 54 else 28

def conflict (r s : Fin 5) (d : Nat) := (mask r s).testBit d

def edges : Edges 5 := [(0,1),(1,2),(2,3),(3,4),(4,0)]

def walk (r s : Fin 5) (d : Nat) : List (Fin 5) :=
  match r.val,s.val,d with
  | 0,0,1 => [0]
  | 0,1,1 => [0, 1]
  | 0,1,2 => [0, 1]
  | 0,1,4 => [0, 4, 3, 2, 1]
  | 0,1,5 => [0, 4, 3, 2, 1]
  | 0,2,2 => [0, 1, 2]
  | 0,2,3 => [0, 4, 3, 2]
  | 0,2,4 => [0, 4, 3, 2]
  | 0,3,2 => [0, 4, 3]
  | 0,3,3 => [0, 1, 2, 3]
  | 0,3,4 => [0, 1, 2, 3]
  | 0,4,1 => [0, 4]
  | 0,4,2 => [0, 4]
  | 0,4,4 => [0, 1, 2, 3, 4]
  | 0,4,5 => [0, 1, 2, 3, 4]
  | 1,0,1 => [1, 0]
  | 1,0,2 => [1, 0]
  | 1,0,4 => [1, 2, 3, 4, 0]
  | 1,0,5 => [1, 2, 3, 4, 0]
  | 1,1,1 => [1]
  | 1,2,1 => [1, 2]
  | 1,2,2 => [1, 2]
  | 1,2,4 => [1, 0, 4, 3, 2]
  | 1,2,5 => [1, 0, 4, 3, 2]
  | 1,3,2 => [1, 2, 3]
  | 1,3,3 => [1, 0, 4, 3]
  | 1,3,4 => [1, 0, 4, 3]
  | 1,4,2 => [1, 0, 4]
  | 1,4,3 => [1, 2, 3, 4]
  | 1,4,4 => [1, 2, 3, 4]
  | 2,0,2 => [2, 1, 0]
  | 2,0,3 => [2, 3, 4, 0]
  | 2,0,4 => [2, 3, 4, 0]
  | 2,1,1 => [2, 1]
  | 2,1,2 => [2, 1]
  | 2,1,4 => [2, 3, 4, 0, 1]
  | 2,1,5 => [2, 3, 4, 0, 1]
  | 2,2,1 => [2]
  | 2,3,1 => [2, 3]
  | 2,3,2 => [2, 3]
  | 2,3,4 => [2, 1, 0, 4, 3]
  | 2,3,5 => [2, 1, 0, 4, 3]
  | 2,4,2 => [2, 3, 4]
  | 2,4,3 => [2, 1, 0, 4]
  | 2,4,4 => [2, 1, 0, 4]
  | 3,0,2 => [3, 4, 0]
  | 3,0,3 => [3, 2, 1, 0]
  | 3,0,4 => [3, 2, 1, 0]
  | 3,1,2 => [3, 2, 1]
  | 3,1,3 => [3, 4, 0, 1]
  | 3,1,4 => [3, 4, 0, 1]
  | 3,2,1 => [3, 2]
  | 3,2,2 => [3, 2]
  | 3,2,4 => [3, 4, 0, 1, 2]
  | 3,2,5 => [3, 4, 0, 1, 2]
  | 3,3,1 => [3]
  | 3,4,1 => [3, 4]
  | 3,4,2 => [3, 4]
  | 3,4,4 => [3, 2, 1, 0, 4]
  | 3,4,5 => [3, 2, 1, 0, 4]
  | 4,0,1 => [4, 0]
  | 4,0,2 => [4, 0]
  | 4,0,4 => [4, 3, 2, 1, 0]
  | 4,0,5 => [4, 3, 2, 1, 0]
  | 4,1,2 => [4, 0, 1]
  | 4,1,3 => [4, 3, 2, 1]
  | 4,1,4 => [4, 3, 2, 1]
  | 4,2,2 => [4, 3, 2]
  | 4,2,3 => [4, 0, 1, 2]
  | 4,2,4 => [4, 0, 1, 2]
  | 4,3,1 => [4, 3]
  | 4,3,2 => [4, 3]
  | 4,3,4 => [4, 0, 1, 2, 3]
  | 4,3,5 => [4, 0, 1, 2, 3]
  | 4,4,1 => [4]

  | _,_,_ => []

theorem certificate (r s : Fin 5) (d : Fin 6) :
    conflict r s d.val=true →
      let R := walk r s d.val
      (0<d.val ∧ d.val≤R.length ∧ R.length≤d.val+1 ∧
       atIndex 0 R 0=r ∧ atIndex 0 R (R.length-1)=s ∧ Chain 0 R (adjacency edges)) := by
  revert r s d
  decide +kernel

theorem restrict : ∀ (r s : Fin 5) (d : Fin 16), conflict r s d.val=true → 0<d.val ∧ d.val<6 := by
  decide +kernel

theorem flip : ∀ (r s : Fin 5) (d : Fin 16), conflict r s d.val=conflict s r d.val := by
  decide +kernel

def plan (p i : Nat) : List Nat × List Nat :=
  match p,i with
  | 12,0 => ([4, 8],[0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14])
  | 12,1 => ([5, 8],[0, 1, 2, 3, 4, 6, 8, 10, 11, 12, 13, 14])
  | 12,2 => ([1, 6, 7, 12],[0, 5, 6, 7, 8, 9, 15, 16, 17, 18, 19, 23])
  | 12,3 => ([5, 8],[0, 1, 2, 3, 4, 5, 7, 10, 11, 12, 13, 14])
  | 12,4 => ([3, 8],[0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])
  | 13,0 => ([4, 9],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14])
  | 13,1 => ([5, 9],[0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 14])
  | 13,2 => ([4, 9],[0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 12, 13, 14])
  | 13,3 => ([5, 9],[0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14])
  | 13,4 => ([4, 9],[0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])
  | 13,5 => ([4, 9],[0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])
  | 14,0 => ([5, 10],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])
  | 14,1 => ([5, 10],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14])
  | 14,2 => ([5, 10],[0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14])
  | 14,3 => ([5, 10],[0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14])
  | 14,4 => ([5, 10],[0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14])
  | 14,5 => ([5, 10],[0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])
  | 14,6 => ([5, 10],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])
  | 15,0 => ([5, 10, 11],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 15, 16, 17, 18, 19])
  | 15,1 => ([5, 6, 11],[0, 1, 2, 3, 4, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19])
  | 15,2 => ([1, 6, 11],[0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19])
  | 15,3 => ([5, 10, 15],[0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14, 16])
  | 15,4 => ([1, 6, 11],[0, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19])
  | 15,5 => ([5, 10, 15],[0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16])
  | 15,6 => ([5, 10, 11],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 18, 19])
  | 15,7 => ([5, 6, 11],[0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19])

  | _,_ => ([],[])

def strip (p i j : Nat) : Nat := ((plan p i).1.filter fun b=>b≤j).length

def diag (j : Nat) (r : Fin 5) := (j+5-r.val)%5

def symbol (p i j : Nat) (r : Fin 5) := 5*strip p i j+diag j r

def Paid (p i : Nat) : Prop :=
  (plan p i).2.length≤p+1 ∧
    (∀ j k : Fin (p+1), strip p i j.val=strip p i k.val → gap j.val k.val≤4) ∧
    (∀ (j : Fin (p+1)) (r : Fin 5), conflict r 0 (gap j.val i)=false →
      conflict r 4 (gap j.val (i+8))=false → symbol p i j.val r ∈ (plan p i).2)

instance (p i : Nat) : Decidable (Paid p i) := by unfold Paid; infer_instance

theorem paid (p i : Nat) (lo : 12≤p) (hi : p≤15) (room : i+8≤p) : Paid p i := by
  have cert : ∀ (p : Fin 16) (i : Fin 8),12≤p.val → i.val+8≤p.val → Paid p.val i.val :=
    by decide +kernel
  exact cert ⟨p,by omega⟩ ⟨i,by omega⟩ lo room

theorem close (r s : Fin 5) (j k : Fin 16) :
    gap j.val k.val≤4 → diag j.val r=diag k.val s →
    (j.val=k.val ∧ r=s) ∨ conflict r s (gap j.val k.val)=true := by
  revert r s j k
  decide +kernel

#print axioms paid
#print axioms close
theorem score {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (lo : 12≤p) (hi : p≤15)
    (i j : Fin (p+1)) (sep : i.val+8=j.val)
    (left : G.Adj (P.vertex i) (Q.vertex 0)) (right : G.Adj (Q.vertex 4) (P.vertex j))
    (chord : G.Adj (Q.vertex 0) (Q.vertex 4)) :
    (∑ r : Fin 5,contacts P (Q.vertex r))≤p+1 := by
  classical
  have physical (a b : Fin 5) (h : adjacency edges a b) : G.Adj (Q.vertex a) (Q.vertex b) := by
    have first (a b : Fin 5) (e : (a,b)∈edges) : G.Adj (Q.vertex a) (Q.vertex b) := by
      simp [edges] at e
      rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Q.step 0
      · exact Q.step 1
      · exact Q.step 2
      · exact Q.step 3
      exact chord.symm
    exact h.elim (first a b) (fun e=>(first b a e).symm)
  have ordered (r s : Fin 5) (x y : Fin (p+1)) (order : x.val<y.val)
      (hitX : G.Adj (Q.vertex r) (P.vertex x)) (hitY : G.Adj (Q.vertex s) (P.vertex y))
      (edge : conflict r s (y.val-x.val)=true) : False := by
    have ready := restrict r s ⟨y.val-x.val,by have := y.isLt;omega⟩ edge
    let d := y.val-x.val
    obtain ⟨low,small,high,first,last,chain⟩ := certificate r s ⟨d,ready.2⟩ edge
    let R := walk r s d
    let n := R.length-1
    have size : R.length=n+1 := by
      change 0<d at low
      change d≤R.length at small
      dsimp [n]
      omega
    obtain ⟨T,tags⟩ := carrier G Q.vertex Q.injective 0 R (adjacency edges) chain physical n size
    have clear (a : Fin (p+1)) (b : Fin (n+1)) : P.vertex a≠T.vertex b := by
      rw [tags]; exact apart a _
    have start : T.vertex ⟨0,by omega⟩=Q.vertex r := by rw [tags]; exact congrArg _ first
    have finish : T.vertex ⟨n,by omega⟩=Q.vertex s := by rw [tags]; exact congrArg _ last
    change d≤R.length at small
    change R.length≤d+1 at high
    exact standard (bridge_detour P T clear x y order
      (by dsimp [d] at small high;omega) (by dsimp [d] at small high;omega)
      (by rw [start];exact hitX.symm) (by rwa [finish]))
  have excluded (r s : Fin 5) (x y : Fin (p+1))
      (hitX : G.Adj (Q.vertex r) (P.vertex x)) (hitY : G.Adj (Q.vertex s) (P.vertex y)) :
      conflict r s (gap x.val y.val)=false := by
    by_contra! bad
    have edge : conflict r s (gap x.val y.val)=true := by simpa using bad
    have width : gap x.val y.val<16 := by unfold gap;have := x.isLt;have := y.isLt;omega
    have pos : 0<gap x.val y.val := (restrict _ _ ⟨_,width⟩ edge).1
    by_cases e : x.val<y.val
    · rw [show gap x.val y.val=y.val-x.val by unfold gap;omega] at edge
      exact ordered r s x y e hitX hitY edge
    have opposite : conflict s r (gap x.val y.val)=true := (flip r s ⟨_,width⟩).symm.trans edge
    rw [show gap x.val y.val=x.val-y.val by unfold gap;omega] at opposite
    unfold gap at pos
    exact ordered s r y x (by omega) hitY hitX opposite
  obtain ⟨length,short,listed⟩ := paid p i.val lo hi (by have := j.isLt;omega)
  let C := {a : Fin 5 × Fin (p+1) // G.Adj (Q.vertex a.1) (P.vertex a.2)}
  let B := (plan p i.val).2.toFinset
  let encode (a : C) : {b // b∈B} := ⟨symbol p i.val a.val.2.val a.val.1,by
    apply List.mem_toFinset.mpr
    exact listed _ _ (excluded _ _ _ _ a.property left.symm) (by rw [sep];exact excluded _ _ _ _ a.property right)⟩
  have once : Function.Injective encode := by
    intro a b same
    have eq : symbol p i.val a.val.2.val a.val.1=symbol p i.val b.val.2.val b.val.1 := congrArg Subtype.val same
    have bounded (x : Nat) (k : Fin 5) : diag x k<5 := Nat.mod_lt _ (by decide)
    have m := bounded a.val.2.val a.val.1
    have n := bounded b.val.2.val b.val.1
    unfold symbol at eq
    have window := short a.val.2 b.val.2 (by omega)
    have diagEq : diag a.val.2.val a.val.1=diag b.val.2.val b.val.1 := by omega
    rcases close a.val.1 b.val.1 ⟨a.val.2.val,by have := a.val.2.isLt;omega⟩
        ⟨b.val.2.val,by have := b.val.2.isLt;omega⟩ window diagEq with ⟨col,row⟩|fail
    · exact Subtype.ext (Prod.ext row (Fin.ext col))
    exact Bool.noConfusion ((excluded _ _ _ _ a.property b.property).symm.trans fail)
  let index : C ≃ (Σ r : Fin 5,{k : Fin (p+1) // G.Adj (Q.vertex r) (P.vertex k)}) :=
    ⟨fun a=>⟨a.val.1,⟨a.val.2,a.property⟩⟩,fun a=>⟨(a.1,a.2.val),a.2.property⟩,
     fun _=>rfl,fun _=>rfl⟩
  have cardRows := Fintype.card_congr index
  rw [Fintype.card_sigma] at cardRows
  change Fintype.card C=(∑ r : Fin 5,contacts P (Q.vertex r)) at cardRows
  have bound := Fintype.card_le_of_injective encode once
  rw [Fintype.card_coe,cardRows] at bound
  exact bound.trans ((List.toFinset_card_le _).trans length)

#print axioms score
end Erdos556External.C18CycleBound
