module
import all C13Order41ContactData
import all C13Order49AnchorWindows
import Mathlib.Data.List.Sublists

/-! Christian Hissibini, private. Check supplemental paths through only
the clique, the return line and its two prescribed end attachments. -/
namespace Erdos556External.C13Order41ContactModel
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def clique (mode : Fin 4) : Nat := min 5 (3+mode.val)
def len (mode : Fin 4) : Nat := if mode=3 then 12 else 11
def width (mode : Fin 4) : Nat := len mode+1+clique mode
abbrev V (mode : Fin 4) := Fin (width mode)

def edge (mode : Fin 4) (x y : V mode) : Bool :=
  let p := len mode
  decide (((x.val≤p ∧ y.val≤p) ∧ (x.val+1=y.val ∨ y.val+1=x.val)) ∨
    (p<x.val ∧ p<y.val ∧ x≠y) ∨ ((x.val=0 ∧ y.val=p+1) ∨ (y.val=0 ∧ x.val=p+1)) ∨
    ((x.val=p ∧ y.val=p+2) ∨ (y.val=p ∧ x.val=p+2)))

def graph (mode : Fin 4) : RamseyC9.Graph (width mode) where
  Adj x y := edge mode x y=true
  symmetric := (by decide +kernel : ∀ m : Fin 4,∀ x y : V m,edge m x y=true→edge m y x=true) mode _ _
  loopless := (by decide +kernel : ∀ m : Fin 4,∀ x : V m,edge m x x≠true) mode

private def raw (mode : Fin 4) (l : Nat) (a b : V mode) : List (V mode) :=
  let w := (C13Order41ContactData.rawPaths[mode.val]?.getD #[])[l-10]?.getD #[]
  (w[a.val*width mode+b.val]?.getD []).map (fun i=>⟨i%width mode,Nat.mod_lt _ (by
    have h := (by decide +kernel : ∀ m : Fin 4,0<width m) mode
    exact h)⟩)

def connects (mode : Fin 4) (l : Nat) (a b : V mode) : Bool :=
  !(raw mode l a b).isEmpty

private def Valid (mode : Fin 4) (l : Nat) (a b : V mode) (w : List (V mode)) : Prop :=
  w.length=l+1 ∧ w.Nodup ∧ w.getD 0 a=a ∧ w.getD l a=b ∧
    ∀ i : Fin l,edge mode (w.getD i.val a) (w.getD (i.val+1) a)=true

private instance (mode : Fin 4) (l : Nat) (a b : V mode) (w : List (V mode)) : Decidable (Valid mode l a b w) := by
  unfold Valid
  infer_instance

private theorem routes (mode : Fin 4) :
    ∀ d : Fin 2,∀ a b : V mode,connects mode (10+d.val) a b=true→
      Valid mode (10+d.val) a b (raw mode (10+d.val) a b) := by
  have all : ∀ mode : Fin 4,∀ d : Fin 2,∀ a b : V mode,connects mode (10+d.val) a b=true→
      Valid mode (10+d.val) a b (raw mode (10+d.val) a b) := by decide +kernel
  exact all mode

theorem path (mode : Fin 4) (l : Nat) (size : l=10 ∨ l=11) (a b : V mode)
    (found : connects mode l a b=true) : Nonempty ((graph mode).SimplePath l a b) := by
  let d : Fin 2 := ⟨l-10,by omega⟩
  have same : 10+d.val=l := by dsimp [d];omega
  obtain ⟨len,distinct,first,last,edges⟩ := routes mode d a b (same.symm ▸ found)
  simp only [same] at len distinct first last edges
  let W := raw mode l a b
  let f (i : Fin (l+1)) := W.getD i.val a
  refine ⟨⟨f,?_,first,last,fun i=>edges ((finCongr same).symm i)⟩⟩
  intro i j eq
  have hi : i.val<W.length := by rw [show W.length=l+1 from len];exact i.isLt
  have hj : j.val<W.length := by rw [show W.length=l+1 from len];exact j.isLt
  exact Fin.ext ((distinct.getD_inj hi hj).mp eq)

private def sublistsOfSize {α : Type} : List α→Nat→List (List α)
  | [],0 => [[]]
  | [],_+1 => []
  | _::_,0 => [[]]
  | a::rest,k+1 => sublistsOfSize rest (k+1)++(sublistsOfSize rest k).map (a::·)

private theorem subset_here {α : Type} {U W : List α} (sub : U.Sublist W) :
    U∈sublistsOfSize W U.length := by
  induction sub with
  | slnil => simp [sublistsOfSize]
  | @cons U W a sub ih =>
    cases U with
    | nil => simp [sublistsOfSize]
    | cons z rest =>
      exact List.mem_append.mpr (Or.inl ih)
  | @cons_cons U W a sub ih =>
    simp only [List.length_cons,sublistsOfSize]
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨U,ih,rfl⟩))

def admissible (mode : Fin 4) (S : List (V mode)) : Bool :=
  let p := len mode
  decide ((S.filter (fun i=>p < i.val)).length<clique mode) &&
  S.all (fun a=>S.all (fun b=> !(decide (a.val≤p ∧ b.val≤p ∧
    3≤b.val-a.val ∧ b.val-a.val≤p+2-(12-clique mode)))))

private def domains (mode : Fin 4) (k : Nat) : List (List (V mode)) :=
  (sublistsOfSize (List.finRange (width mode)) k).filter (admissible mode)

def crown (mode : Fin 4) : Nat := if mode=3 then 8 else 7

private def forbids_single (mode : Fin 4) : Bool :=
  (domains mode (crown mode)).all (fun S=>S.any (fun x=>S.any (connects mode 11 x)))

private theorem mode1 : forbids_single 1=true := by decide +kernel
private theorem mode2 : forbids_single 2=true := by decide +kernel
private theorem mode3 : forbids_single 3=true := by decide +kernel

private theorem all_single (mode : Fin 4) (proper : mode≠0) : forbids_single mode=true := by
  have cases : ∀ m : Fin 4,m≠0→m=1 ∨ m=2 ∨ m=3 := by decide +kernel
  rcases cases mode proper with rfl|rfl|rfl
  · exact mode1
  · exact mode2
  exact mode3

private theorem member (mode : Fin 4) {S : List (V mode)} {k : Nat}
    (sub : S.Sublist (List.finRange (width mode))) (size : S.length=k)
    (good : admissible mode S=true) : S∈domains mode k := by
  apply List.mem_filter.mpr
  exact ⟨size ▸ subset_here sub,good⟩

theorem single (mode : Fin 4) (proper : mode≠0) (S : List (V mode))
    (sub : S.Sublist (List.finRange (width mode))) (size : S.length=crown mode)
    (shape : admissible mode S=true) :
    ∃ a∈S,∃ b∈S,Nonempty ((graph mode).SimplePath 11 a b) := by
  obtain ⟨a,ha,yes⟩ := List.any_eq_true.mp (List.all_eq_true.mp (all_single mode proper) _
    (member mode sub size shape))
  obtain ⟨b,hb,hit⟩ := List.any_eq_true.mp yes
  exact ⟨a,ha,b,hb,path mode 11 (Or.inr rfl) a b hit⟩

private def hasLink (S W : List (V 0)) : Bool :=
  S.any (fun a=>W.any (connects 0 10 a))

private def firstK3 : List (List (V 0)) := domains 0 6

private theorem full_pairs : firstK3.all (fun S=>firstK3.all (hasLink S))=true := by decide +kernel

theorem pair (S W : List (V 0))
    (sSub : S.Sublist (List.finRange (width 0))) (wSub : W.Sublist (List.finRange (width 0)))
    (sSize : S.length=6) (wSize : W.length=6)
    (sGood : admissible 0 S=true) (wGood : admissible 0 W=true) :
    ∃ a∈S,∃ b∈W,Nonempty ((graph 0).SimplePath 10 a b) := by
  have yes := List.all_eq_true.mp (List.all_eq_true.mp full_pairs S (member 0 sSub sSize sGood))
    W (member 0 wSub wSize wGood)
  obtain ⟨a,ha,next⟩ := List.any_eq_true.mp yes
  obtain ⟨b,hb,found⟩ := List.any_eq_true.mp next
  exact ⟨a,ha,b,hb,path 0 10 (Or.inl rfl) a b found⟩

#print axioms single
#print axioms pair
end Erdos556External.C13Order41ContactModel

