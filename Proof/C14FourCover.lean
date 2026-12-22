module
import all C16Rows
namespace Erdos556External.C14FourCover
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension C18CycleBlock C16RingPressure
open PathDoubleSweep (contacts)
open ShortExteriorSplice (ExtendsBy)
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000
universe u

def rows (a : Fin 5) : Fin 6 := if a=2 then 5 else a.castSucc

def gap (i j : Nat) : Nat := i-j+(j-i)

def color (plan : Nat) (a : Fin 5) (j : Nat) : Nat := plan >>> (4*(5*j+a.val)) &&& 15

def Valid (w cap i g : Nat) (tab : Pattern 5) (plan : Nat) : Prop :=
  ∀ a : Fin 5,∀ j : Fin w,
    ¬Forbidden 7 tab a 0 (gap j.val i) → ¬Forbidden 7 tab a 4 (gap j.val (i+g)) →
      color plan a j.val<cap ∧
      ∀ b : Fin 5,∀ k : Fin w,color plan a j.val=color plan b k.val →
        (a=b ∧ j=k) ∨ Forbidden 7 tab a b (gap j.val k.val)

instance (w cap i g : Nat) (tab : Pattern 5) (plan : Nat) : Decidable (Valid w cap i g tab plan) := by
  unfold Valid
  infer_instance

def All (w cap g : Nat) (tab : Pattern 5) (plan : Nat→Nat) : Prop :=
  ∀ i : Fin (w-g),Valid w cap i.val g tab (plan i.val)
instance (w cap g : Nat) (tab : Pattern 5) (plan : Nat→Nat) : Decidable (All w cap g tab plan) := by
  unfold All
  infer_instance

private theorem mirror {tab : Pattern 5} {a b : Fin 5} {d : Nat}
    (bad : Forbidden 7 tab a b d) : Forbidden 7 tab b a d := by
  rcases bad with ⟨d1,rfl⟩|⟨lo,hi,ne,pay⟩
  · exact Or.inl ⟨d1,rfl⟩
  refine Or.inr ⟨lo,hi,ne.symm,?_⟩
  rwa [min_comm,max_comm]

theorem score {V : Type u} {p w cap g upper : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (standard : ¬Extends P) (absent : ¬ExtendsBy P upper)
    (v : Fin 6→V) (once : Function.Injective v) (out : ∀ i j,P.vertex i≠v j)
    (start finish : Fin (p+1)) (fits : p<w) (sep : start.val+g=finish.val)
    (enter : G.Adj (P.vertex start) (v 0)) (leave : G.Adj (v 4) (P.vertex finish))
    (present : Links 5) (known : ∀ i j,present i j=true→G.Adj (v i) (v j))
    (tab : Pattern 5) (data : Fin 5→Fin 5→Fin 7→Segment) (cert : Certified upper present rows tab data)
    (plan : Nat→Nat) (all : All w cap g tab plan) :
    (∑ a : Fin 5,contacts P (v (rows a)))≤cap := by
  classical
  have ordered (a b : Fin 5) (i j : Fin (p+1)) (before : i.val < j.val)
      (barred : Forbidden 7 tab a b (j.val-i.val))
      (left : G.Adj (v (rows a)) (P.vertex i)) (right : G.Adj (v (rows b)) (P.vertex j)) : False := by
    have sane : j.val-i.val<7 := by rcases barred with h|h <;> omega
    by_cases same : a=b
    · subst b
      have adjacent : j.val=i.val+1 := by
        rcases barred with h|h
        · omega
        exact (h.2.2.1 rfl).elim
      exact standard (CommonNeighborExtension.consecutive (fun _ _ e=>e.symm) P
        (v (rows a)) (fun k=>out k (rows a)) i j adjacent.symm left right)
    let d : Fin 7 := ⟨j.val-i.val,sane⟩
    let R := data a b d
    obtain ⟨positive,lower,higher,first,last,injective,edges⟩ := cert a b d same barred
    let T : Path G.Adj (R.length+1) :=
      ⟨fun i=>v (R.atIndex 5 i.val),once.comp injective,fun t=>known _ _ (edges t)⟩
    have firstHit : G.Adj (P.vertex i) (T.vertex 0) := by
      change G.Adj (P.vertex i) (v (R.atIndex 5 0))
      rw [first]
      exact left.symm
    have lastHit : G.Adj (T.vertex (Fin.last R.length)) (P.vertex j) := by
      change G.Adj (v (R.atIndex 5 R.length)) (P.vertex j)
      rw [last]
      exact right
    have clear (k : Fin (p+1)) (l : Fin (R.length+1)) : P.vertex k≠T.vertex l := out k _
    exact absent (C16FanGrowth.bridge P T clear i j before
      (by change R.length+2≤j.val-i.val+upper at lower;omega)
      (by change j.val-i.val≤R.length+1 at higher;omega) firstHit lastHit)
  have free (a b : Fin 5) (i j : Fin (p+1))
      (left : G.Adj (v (rows a)) (P.vertex i)) (right : G.Adj (v (rows b)) (P.vertex j)) :
      ¬Forbidden 7 tab a b (gap i.val j.val) := by
    intro bad
    have pos : 0 < gap i.val j.val := by rcases bad with h|h <;> omega
    unfold gap at pos bad
    by_cases before : i.val < j.val
    · rw [show i.val-j.val+(j.val-i.val)=j.val-i.val by omega] at bad
      exact ordered a b i j before bad left right
    rw [show i.val-j.val+(j.val-i.val)=i.val-j.val by omega] at bad
    exact ordered b a j i (by omega) (mirror bad) right left
  let C := {a : Fin 5 × Fin (p+1) // G.Adj (v (rows a.1)) (P.vertex a.2)}
  have verified := all ⟨start.val,by have:=finish.isLt;omega⟩
  let lift (j : Fin (p+1)) : Fin w := ⟨j.val,by have:=j.isLt;omega⟩
  have first (a : C) := free a.val.1 0 a.val.2 start a.property enter.symm
  have last (a : C) : ¬Forbidden 7 tab a.val.1 4 (gap a.val.2.val (start.val+g)) := by
    rw [sep]
    exact free _ _ _ _ a.property leave
  let encode (a : C) : Fin cap :=
    ⟨color (plan start.val) a.val.1 a.val.2.val,(verified _ (lift a.val.2) (first a) (last a)).1⟩
  have inj : Function.Injective encode := by
    intro a b same
    have eq : color (plan start.val) a.val.1 a.val.2.val=color (plan start.val) b.val.1 b.val.2.val :=
      congrArg Fin.val same
    rcases (verified _ (lift a.val.2) (first a) (last a)).2 b.val.1 (lift b.val.2) eq with ⟨row,col⟩|bad
    · exact Subtype.ext (Prod.ext row (Fin.ext (congrArg (fun j : Fin w=>j.val) col)))
    exact (free _ _ _ _ a.property b.property bad).elim
  let index : C ≃ (Σ a : Fin 5,{j : Fin (p+1) // G.Adj (v (rows a)) (P.vertex j)}) :=
    ⟨fun a=>⟨a.val.1,⟨a.val.2,a.property⟩⟩,fun a=>⟨(a.1,a.2.val),a.2.property⟩,
     fun _=>rfl,fun _=>rfl⟩
  have cardRows := Fintype.card_congr index
  rw [Fintype.card_sigma] at cardRows
  change Fintype.card C=(∑ r : Fin 5,contacts P (v (rows r))) at cardRows
  have bound := Fintype.card_le_of_injective encode inj
  rw [Fintype.card_fin,cardRows] at bound
  exact bound

#print axioms score
end Erdos556External.C14FourCover
