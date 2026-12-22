module
import all C13SixGoodCut

/-! At most twelve missing crossing edges on twenty-eight vertices.
Translate eleven-edge paths in the same cyclic coordinates on both shores.
Each missing edge can spoil at most one translated path. -/
namespace Erdos556External.C13DenseCutElevenPaths

open RamseyC12 C13PathsOnDisjointSets
open C13PartitionEdgeLedger (directed)
open C13SixGoodCut (totalDefect)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def width (m : Fin 4) := 10+m.val
private abbrev Code (m : Fin 4) := Fin (width m+1)

private def left (m : Fin 4) (r : Fin (width m)) (i : Nat) : Code m :=
  if i=0 then 0
  else ⟨(r.val+i-1)%width m+1,by have h:=Nat.mod_lt (r.val+i-1) (show 0<width m by simp [width]);omega⟩

private def right (m : Fin 4) (r : Fin (width m)) (i : Nat) : Code m :=
  if i=5 then 0
  else ⟨(r.val+width m-i)%width m+1,by have h:=Nat.mod_lt (r.val+width m-i) (show 0<width m by simp [width]);omega⟩

private def route (m : Fin 4) (r : Fin (width m)) (i : Fin 12) : Code m ⊕ Code m :=
  if i.val%2=0 then .inl (left m r (i.val/2)) else .inr (right m r (i.val/2))

private def edge (m : Fin 4) (r : Fin (width m)) (i : Fin 11) : Code m × Code m :=
  (left m r ((i.val+1)/2),right m r (i.val/2))

private theorem once (m : Fin 4) (r : Fin (width m)) : Function.Injective (route m r) := by
  have finite : ∀ m : Fin 4,∀ r : Fin (width m),∀ i j : Fin 12,
      route m r i=route m r j→i=j := by decide +kernel
  exact finite m r

private theorem edge_once (m : Fin 4) {a b : Fin (width m)} {i j : Fin 11}
    (eq : edge m a i=edge m b j) : a=b := by
  have finite (m : Fin 4) : ∀ a b : Fin (width m),∀ i j : Fin 11,
      edge m a i=edge m b j→a=b := by fin_cases m <;> decide +kernel
  exact finite m a b i j eq

private theorem placement {n q : Nat} (A : Finset (Fin n)) {x : Fin n} (hx : x∈A)
    (room : q+1≤A.card) : ∃ f : Fin (q+1) ↪ Fin n, f 0=x ∧ ∀ i,f i∈A := by
  classical
  let R := A.erase x
  have slots : q≤R.card := by dsimp [R];rw [Finset.card_erase_of_mem hx];omega
  let selected (i : Fin (q+1)) (nz : i≠0) : ↥R :=
    R.equivFin.symm (Fin.castLE slots ⟨i.val-1,by have:=i.isLt;omega⟩)
  let f (i : Fin (q+1)) : Fin n := if h : i=0 then x else (selected i h).val
  have fzero : f 0=x := by simp [f]
  have other {i : Fin (q+1)} (nz : i≠0) : f i∈R := by simpa only [f,dite_eq_right nz] using (selected i nz).property
  have notX {i : Fin (q+1)} (nz : i≠0) : f i≠x := (Finset.mem_erase.mp (other nz)).1
  have injective : Function.Injective f := by
    intro i j same
    by_cases iz : i=0
    · by_cases jz : j=0
      · exact iz.trans jz.symm
      exact False.elim (notX jz (same.symm.trans (by simpa only [iz] using fzero)))
    by_cases jz : j=0
    · exact False.elim (notX iz (same.trans (by simpa only [jz] using fzero)))
    simp only [f,dite_eq_right iz,dite_eq_right jz] at same
    have encoding := R.equivFin.symm.injective (Subtype.ext same)
    have values := congrArg Fin.val encoding
    apply Fin.ext
    have ip : (i : Nat) ≠ 0 := fun h=>iz (Fin.ext h)
    have jp : (j : Nat) ≠ 0 := fun h=>jz (Fin.ext h)
    change i.val-1=j.val-1 at values
    omega
  refine ⟨⟨f,injective⟩,fzero,?_⟩
  intro i
  by_cases h : i=0
  · change f i∈A
    simpa only [h,fzero] using hx
  exact Finset.erase_subset _ _ (other h)

private theorem missing_count {n : Nat} (G : Graph n) (A B : Finset (Fin n)) :
    ((A.product B).filter (fun z=>G.adj z.1 z.2≠true)).card=totalDefect G A B := by
  have partition := Finset.card_filter_add_card_filter_not (s:=A.product B) (fun z=>G.adj z.1 z.2=true)
  have positives : ((A.product B).filter (fun z=>G.adj z.1 z.2=true)).card=directed G A B := by
    rw [Finset.card_eq_sum_ones,Finset.sum_filter]
    change (∑ a ∈ A ×ˢ B, if G.adj a.1 a.2=true then 1 else 0)=directed G A B
    rw [Finset.sum_product]
    rfl
  rw [positives,show (A.product B).card=A.card*B.card from Finset.card_product A B] at partition
  unfold totalDefect
  exact Nat.eq_sub_of_add_eq (Nat.add_comm _ _ |>.trans partition)

theorem paths {n : Nat} (G : Graph n) {A B : Finset (Fin n)} (apart : Disjoint A B)
    (mode : Fin 4) (aRoom : width mode+1≤A.card) (bRoom : width mode+1≤B.card)
    (defects : totalDefect G A B<width mode) {x y : Fin n} (hx : x∈A) (hy : y∈B) :
    Nonempty (On (relation G) 11 x y (↑(A∪B) : Set (Fin n))) := by
  classical
  obtain ⟨f,fx,fA⟩ := placement A hx aRoom
  obtain ⟨g,gy,gB⟩ := placement B hy bRoom
  let live : Code mode ⊕ Code mode → Fin n := Sum.elim f g
  have liveInj : Function.Injective live := by
    rintro (a|b) (c|d) e
    · exact congrArg Sum.inl (f.injective e)
    · change f a=g d at e
      exact False.elim ((Finset.disjoint_left.mp apart) (fA a) (by rw [e];exact gB d))
    · change g b=f c at e
      exact False.elim ((Finset.disjoint_left.mp apart) (fA c) (by rw [←e];exact gB b))
    · exact congrArg Sum.inr (g.injective e)
  let weave (r : Fin (width mode)) (i : Fin 12) := live (route mode r i)
  let cross (r : Fin (width mode)) (i : Fin 11) : Fin n × Fin n :=
    (f (edge mode r i).1,g (edge mode r i).2)
  have relation_of_edges (r : Fin (width mode)) (i : Fin 11)
      (present : G.adj (cross r i).1 (cross r i).2=true) :
      (relation G).Adj (weave r i.castSucc) (weave r i.succ) := by
    have reverse : G.adj (cross r i).2 (cross r i).1=true := (relation G).symmetric present
    fin_cases i <;> first | exact present | exact reverse
  have here (r : Fin (width mode)) (i : Fin 12) : weave r i∈A∪B := by
    unfold weave route
    split
    · exact Finset.mem_union_left _ (fA _)
    exact Finset.mem_union_right _ (gB _)
  have candidate (r : Fin (width mode)) (all : ∀ i,G.adj (cross r i).1 (cross r i).2=true) :
      Nonempty (On (relation G) 11 x y (↑(A∪B) : Set (Fin n))) :=
    ⟨⟨⟨weave r,liveInj.comp (once mode r),fx,gy,fun i=>relation_of_edges r i (all i)⟩,
        fun i=>here r i⟩⟩
  by_contra noPath
  have absent (r : Fin (width mode)) : ∃ i,G.adj (cross r i).1 (cross r i).2≠true := by
    by_contra! all
    exact noPath (candidate r all)
  let bad (r : Fin (width mode)) := cross r (Classical.choose (absent r))
  let missing := (A.product B).filter (fun z=>G.adj z.1 z.2≠true)
  have belongs (r : Fin (width mode)) : bad r∈missing :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨fA _,gB _⟩,Classical.choose_spec (absent r)⟩
  have apartPaths : Function.Injective bad := by
    intro r s eq
    apply edge_once mode (i:=Classical.choose (absent r)) (j:=Classical.choose (absent s))
    exact Prod.ext (f.injective (congrArg Prod.fst eq)) (g.injective (congrArg Prod.snd eq))
  have counted := Finset.card_le_card_of_injOn (s:=Finset.univ)
    (t:=missing) bad (fun a _=>belongs a) apartPaths.injOn
  rw [Finset.card_univ,Fintype.card_fin,show missing.card=totalDefect G A B from missing_count G A B] at counted
  omega

theorem from_edges {n : Nat} (G : Graph n) {A B : Finset (Fin n)} (apart : Disjoint A B)
    (order : A.card+B.card=28) (dense : 184≤directed G A B)
    {x y : Fin n} (hx : x∈A) (hy : y∈B) :
    Nonempty (On (relation G) 11 x y (↑(A∪B) : Set (Fin n))) := by
  have each (z : Fin n) (_ : z∈A) :
      (C13CliqueTenRowLedger.row G B z).card≤B.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have cap := Finset.sum_le_sum each
  rw [←C13CliqueTenRowLedger.directed_rows,Finset.sum_const,Nat.nsmul_eq_mul] at cap
  have finite : ∀ a : Fin 29,184≤a.val*(28-a.val)→
      ∃ m : Fin 4,width m+1≤a.val ∧ width m+1≤28-a.val ∧ a.val*(28-a.val)-184<width m := by decide +kernel
  obtain ⟨m,aRoom,bRoom,gap⟩ := finite ⟨A.card,by omega⟩
    (by rw [show 28-A.card=B.card by omega];exact dense.trans cap)
  change width m+1≤A.card at aRoom
  change width m+1≤28-A.card at bRoom
  change A.card*(28-A.card)-184<width m at gap
  rw [show 28-A.card=B.card by omega] at bRoom gap
  exact paths G apart m aRoom bRoom (lt_of_le_of_lt (Nat.sub_le_sub_left dense _) gap) hx hy

#print axioms from_edges
end Erdos556External.C13DenseCutElevenPaths
