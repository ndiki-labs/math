module
import all C13Order44CrownData
import all C13Order49AnchorWindows
import Mathlib.Data.List.Sublists

/-! Christian Hissibini, private. Verify paths and classify contact rows on the fixed
clique and its return with the two prescribed end attachments. -/
namespace Erdos556External.C13Order44CrownModel
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def clique (mode : Fin 4) : Nat := (#[5,5,3,4] : Array Nat)[mode.val]?.getD 5
def len (mode : Fin 4) : Nat := (#[11,13,13,12] : Array Nat)[mode.val]?.getD 11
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
  let w := (C13Order44CrownData.paths[mode.val]?.getD #[])[l-6]?.getD #[]
  (w[a.val*width mode+b.val]?.getD []).map (fun i=>⟨i%width mode,Nat.mod_lt _ (by
    have h := (by decide +kernel : ∀ m : Fin 4,0<width m) mode
    exact h)⟩)

def connects (mode : Fin 4) (l : Nat) (a b : V mode) : Bool :=
  let lengths := C13Order44CrownData.links[mode.val]?.getD #[]
  let links := lengths[l-6]?.getD #[]
  ((links[a.val]?.getD 0).testBit b.val)

private def Valid (mode : Fin 4) (l : Nat) (a b : V mode) (w : List (V mode)) : Prop :=
  w.length=l+1 ∧ w.Nodup ∧ w.getD 0 a=a ∧ w.getD l a=b ∧
    ∀ i : Fin l,edge mode (w.getD i.val a) (w.getD (i.val+1) a)=true

private instance (mode : Fin 4) (l : Nat) (a b : V mode) (w : List (V mode)) : Decidable (Valid mode l a b w) := by
  unfold Valid
  infer_instance

private theorem routes (mode : Fin 4) :
    ∀ d : Fin 6,∀ a b : V mode,connects mode (6+d.val) a b=true→
      Valid mode (6+d.val) a b (raw mode (6+d.val) a b) := by
  have all : ∀ mode : Fin 4,∀ d : Fin 6,∀ a b : V mode,connects mode (6+d.val) a b=true→
      Valid mode (6+d.val) a b (raw mode (6+d.val) a b) := by decide +kernel
  exact all mode

theorem path (mode : Fin 4) (l : Nat) (low : 6≤l) (high : l≤11) (a b : V mode)
    (found : connects mode l a b=true) : Nonempty ((graph mode).SimplePath l a b) := by
  let d : Fin 6 := ⟨l-6,by omega⟩
  have same : 6+d.val=l := by dsimp [d];omega
  obtain ⟨len,distinct,first,last,edges⟩ := routes mode d a b (same.symm ▸ found)
  simp only [same] at len distinct first last edges
  let W := raw mode l a b
  let f (i : Fin (l+1)) := W.getD i.val a
  refine ⟨⟨f,?_,first,last,fun i=>edges ((finCongr same).symm i)⟩⟩
  intro i j eq
  have hi : i.val<W.length := by rw [show W.length=l+1 from len];exact i.isLt
  have hj : j.val<W.length := by rw [show W.length=l+1 from len];exact j.isLt
  exact Fin.ext ((distinct.getD_inj hi hj).mp eq)

def admissible (mode : Fin 4) (S : List (V mode)) : Bool :=
  let p := len mode
  decide ((S.filter (fun i=>p < i.val)).length<clique mode) &&
  S.all (fun a=>S.all (fun b=> !(decide (a.val≤p ∧ b.val≤p ∧
    3≤b.val-a.val ∧ b.val-a.val≤p+2-(12-clique mode)))))

def lineBound (mode : Fin 4) (S : List (V mode)) : Bool :=
  let p := len mode
  let t := 12-clique mode
  if 2≤(S.filter (fun i=>p < i.val)).length then
    S.all (fun i=>decide (p < i.val ∨
      (¬(t ≤ i.val + 1 ∧ i.val + 1 < p) ∧ ¬(t ≤ p - i.val + 1 ∧ p - i.val + 1 < p))))
  else true

def noSingle (mode : Fin 4) (S : List (V mode)) : Bool :=
  !(S.any (fun a=>S.any (connects mode 11 a)))

def row (mode : Fin 4) (S : List (V mode)) : Bool :=
  (admissible mode S && lineBound mode S) && noSingle mode S

private theorem row_sublist (mode : Fin 4) {X Y : List (V mode)} (sub : X.Sublist Y)
    (ok : row mode Y=true) : row mode X=true := by
  have ⟨part,single⟩ := Bool.and_eq_true_iff.mp ok
  have ⟨ad,lines⟩ := Bool.and_eq_true_iff.mp part
  have shorter := (sub.filter (fun i : V mode=>decide (len mode < i.val))).length_le
  have good : admissible mode X=true := by
    unfold admissible at ad ⊢
    have pair := Bool.and_eq_true_iff.mp ad
    refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true (lt_of_le_of_lt shorter (of_decide_eq_true pair.1)),?_⟩
    apply List.all_eq_true.mpr
    intro a ha
    apply List.all_eq_true.mpr
    intro b hb
    exact List.all_eq_true.mp (List.all_eq_true.mp pair.2 a (sub.subset ha)) b (sub.subset hb)
  have sides : lineBound mode X=true := by
    unfold lineBound at lines ⊢
    dsimp only at lines ⊢
    split
    · rename_i h
      rw [ite_eq_left (h.trans shorter)] at lines
      exact List.all_eq_true.mpr (fun i hi=>List.all_eq_true.mp lines i (sub.subset hi))
    rfl
  have alone : noSingle mode X=true := by
    unfold noSingle at single ⊢
    rw [Bool.not_eq_true'] at single ⊢
    apply Bool.eq_false_of_ne_true
    intro h
    obtain ⟨a,ha,hit⟩ := List.any_eq_true.mp h
    obtain ⟨b,hb,hit⟩ := List.any_eq_true.mp hit
    have found : (Y.any (fun a=>Y.any (connects mode 11 a)))=true :=
      List.any_eq_true.mpr ⟨a,sub.subset ha,List.any_eq_true.mpr ⟨b,sub.subset hb,hit⟩⟩
    rw [found] at single
    contradiction
  simp [row,good,sides,alone]

private def collect (mode : Fin 4) : List (V mode)→Nat→List (List (V mode))
  | _,0 => [[]]
  | [],_+1 => []
  | a::rest,k+1 => collect mode rest (k+1)++
    ((collect mode rest k).map (a::·)).filter (row mode)

private theorem collected (mode : Fin 4) {X Y : List (V mode)} (sub : X.Sublist Y)
    (ok : row mode X=true) : X∈collect mode Y X.length := by
  induction sub with
  | slnil => simp [collect]
  | @cons X Y a sub ih =>
    cases X with
    | nil => simp [collect]
    | cons z rest => exact List.mem_append.mpr (Or.inl (ih ok))
  | @cons_cons X Y a sub ih =>
    simp only [List.length_cons,collect]
    apply List.mem_append.mpr
    refine Or.inr (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨X,?_,rfl⟩,ok⟩)
    exact ih (row_sublist mode (List.Sublist.cons _ (List.Sublist.refl X)) ok)

private def allowed (mode : Fin 4) (k : Nat) : List (List (V mode)) :=
  collect mode (List.finRange (width mode)) k

private theorem member (mode : Fin 4) {S : List (V mode)} {k : Nat}
    (sub : S.Sublist (List.finRange (width mode))) (size : S.length=k)
    (good : row mode S=true) : S∈allowed mode k := size ▸ collected mode sub good

def cap (mode : Fin 4) : Nat := (#[6,7,6,5] : Array Nat)[mode.val]?.getD 7

private theorem empty0 : (allowed 0 (cap 0+1)).isEmpty=true := by decide +kernel
private theorem empty1 : (allowed 1 (cap 1+1)).isEmpty=true := by decide +kernel

private theorem empty2 : (allowed 2 (cap 2+1)).isEmpty=true := by decide +kernel
private theorem empty3 : (allowed 3 (cap 3+1)).isEmpty=true := by decide +kernel

private theorem empty (mode : Fin 4) : (allowed mode (cap mode+1)).isEmpty=true := by
  fin_cases mode
  · exact empty0
  · exact empty1
  · exact empty2
  exact empty3

theorem row_bound (mode : Fin 4) (S : List (V mode))
    (sub : S.Sublist (List.finRange (width mode))) (size : S.length=cap mode+1)
    (good : row mode S=true) : False := by
  have inside := member mode sub size good
  have eq : allowed mode (cap mode+1)=[] := List.isEmpty_iff.mp (empty mode)
  rw [eq] at inside
  exact List.not_mem_nil inside

def linked (mode : Fin 4) (ell : Nat) (S W : List (V mode)) : Bool :=
  S.any (fun a=>W.any (connects mode ell a))

private def coverage (mode : Fin 4) (ell k l : Nat) : Bool :=
  (allowed mode k).all (fun S=>(allowed mode l).all (linked mode ell S))

private theorem eleven : coverage 0 6 6 6=true := by decide +kernel
private theorem thirteen : coverage 1 7 7 7=true := by decide +kernel

private theorem triangle : coverage 2 10 6 6=true := by decide +kernel

inductive Window : Fin 4 → Nat → Nat → Nat → Prop where
  | eleven : Window 0 6 6 6
  | thirteen : Window 1 7 7 7
  | triangle : Window 2 10 6 6

theorem adjacent {mode : Fin 4} {ell k l : Nat} (window : Window mode ell k l)
    (S W : List (V mode)) (sSub : S.Sublist (List.finRange (width mode)))
    (wSub : W.Sublist (List.finRange (width mode))) (sSize : S.length=k) (wSize : W.length=l)
    (sGood : row mode S=true) (wGood : row mode W=true) :
    ∃ a∈S,∃ b∈W,connects mode ell a b=true := by
  have checked : coverage mode ell k l=true := by
    cases window
    · exact eleven
    · exact thirteen
    exact triangle
  have yes := List.all_eq_true.mp (List.all_eq_true.mp checked S (member mode sSub sSize sGood)) W
    (member mode wSub wSize wGood)
  obtain ⟨a,ha,hit⟩ := List.any_eq_true.mp yes
  obtain ⟨b,hb,hit⟩ := List.any_eq_true.mp hit
  exact ⟨a,ha,b,hb,hit⟩

#print axioms row_bound
#print axioms adjacent
end Erdos556External.C13Order44CrownModel
