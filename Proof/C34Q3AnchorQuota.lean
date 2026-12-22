module
import all C34FullColumnGaps

namespace Erdos556External.C34Q3AnchorQuota

open scoped Classical
set_option autoImplicit false

private theorem order_gap {p : Nat} (F : Finset (Fin (p+1)))
    (spread : ∀ a∈F,∀ b∈F,a≠b → a.val+5 ≤ b.val ∨ b.val+5 ≤ a.val)
    (i j : Fin F.card) (ij : i < j) :
    (F.orderEmbOfFin rfl i).val+5 ≤ (F.orderEmbOfFin rfl j).val := by
  let ordered := F.orderEmbOfFin rfl
  have strict := ordered.strictMono ij
  rcases spread _ (F.orderEmbOfFin_mem rfl i) _ (F.orderEmbOfFin_mem rfl j) (ne_of_lt strict) with yes|no
  · exact yes
  change (ordered i).val < (ordered j).val at strict
  change (ordered j).val+5 ≤ (ordered i).val at no
  omega

private theorem keep_of_near {p : Nat} {full : Fin (p+1)→Prop}
    (a j : Fin (p+1)) (ha : full a) (different : j.val≠a.val)
    (one : j.val≤a.val+5) (two : a.val≤j.val+5) :
    j∈C36Q3Keep.kept full :=
  (C36Q3Keep.mem_kept full j).2 ⟨a,ha,fun e=>different (congrArg Fin.val e),one,two⟩

theorem ten {p : Nat} (full : Fin (p+1)→Prop) (F : Finset (Fin (p+1)))
    (occurs : ∀ a∈F,full a)
    (spread : ∀ a∈F,∀ b∈F,a≠b → a.val+5 ≤ b.val ∨ b.val+5 ≤ a.val)
    (long : 20≤p) (two : 2≤F.card) :
    10≤(C36Q3Keep.kept full).card := by
  classical
  let i : Fin F.card := ⟨0,by omega⟩
  let j : Fin F.card := ⟨1,by omega⟩
  let a := F.orderEmbOfFin rfl i
  let b := F.orderEmbOfFin rfl j
  have ha : full a := occurs _ (F.orderEmbOfFin_mem rfl i)
  have hb : full b := occurs _ (F.orderEmbOfFin_mem rfl j)
  have separated : a.val+5 ≤ b.val := order_gap F spread i j (by change 0 < 1;omega)
  have aRight : a.val+5≤p := by have limit:=b.isLt;omega
  have bLeft : 5≤b.val := by omega
  by_cases aLeft : 5≤a.val
  · exact C36Q3Keep.ten full a ha aLeft aRight
  by_cases bRight : b.val+5≤p
  · exact C36Q3Keep.ten full b hb bLeft bRight
  let placeL (x : Fin 5) : Fin (p+1) := ⟨a.val+x.val+1,by have h:=x.isLt;omega⟩
  let placeR (x : Fin 5) : Fin (p+1) := ⟨b.val-(x.val+1),by have h:=b.isLt;omega⟩
  have safeL (x : Fin 5) : placeL x∈C36Q3Keep.kept full := by
    apply keep_of_near a _ ha <;> dsimp [placeL] <;> have h:=x.isLt <;> omega
  have safeR (x : Fin 5) : placeR x∈C36Q3Keep.kept full := by
    apply keep_of_near b _ hb <;> dsimp [placeR] <;> have h:=x.isLt <;> omega
  let map : Fin 5 ⊕ Fin 5 → ↥(C36Q3Keep.kept full)
    | .inl x => ⟨placeL x,safeL x⟩
    | .inr x => ⟨placeR x,safeR x⟩
  have once : Function.Injective map := by
    intro x y same
    have eq := congrArg (fun v : ↥(C36Q3Keep.kept full)=>v.val.val) same
    cases x <;> cases y
    · rename_i x y
      change a.val+x.val+1=a.val+y.val+1 at eq
      exact congrArg Sum.inl (Fin.ext (by omega))
    · rename_i x y
      have hx := x.isLt
      have hy := y.isLt
      change a.val+x.val+1=b.val-(y.val+1) at eq
      omega
    · rename_i x y
      have hx := x.isLt
      have hy := y.isLt
      change b.val-(x.val+1)=a.val+y.val+1 at eq
      omega
    rename_i x y
    have hx := x.isLt
    have hy := y.isLt
    change b.val-(x.val+1)=b.val-(y.val+1) at eq
    exact congrArg Sum.inr (Fin.ext (by omega))
  simpa only [Fintype.card_sum,Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective map once

private theorem add_column {p : Nat} (full : Fin (p+1)→Prop) (a x : Fin (p+1))
    (ha : full a) (left : 5≤a.val) (right : a.val+5≤p)
    (far : x.val+5 < a.val ∨ a.val+5 < x.val) (keep : x∈C36Q3Keep.kept full) :
    11≤(C36Q3Keep.kept full).card := by
  classical
  let A := C36Q3Keep.kept (fun i=>i=a)
  have localCount : 10≤A.card := C36Q3Keep.ten (fun i=>i=a) a rfl left right
  have absent : x∉A := by
    intro yes
    obtain ⟨b,rfl,_,leftle,rightle⟩ := (C36Q3Keep.mem_kept (fun i=>i=a) x).1 yes
    omega
  have sub : insert x A⊆C36Q3Keep.kept full := by
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl|hb
    · exact keep
    obtain ⟨t,rfl,diff,u,v⟩ := (C36Q3Keep.mem_kept (fun i=>i=a) b).1 hb
    exact (C36Q3Keep.mem_kept full b).2 ⟨t,ha,diff,u,v⟩
  have bound := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem absent] at bound
  omega

theorem eleven {p : Nat} (full : Fin (p+1)→Prop) (F : Finset (Fin (p+1)))
    (occurs : ∀ a∈F,full a)
    (spread : ∀ a∈F,∀ b∈F,a≠b → a.val+5 ≤ b.val ∨ b.val+5 ≤ a.val)
    (long : 25≤p) (three : 3≤F.card) :
    11≤(C36Q3Keep.kept full).card := by
  classical
  have pos : 0 < F.card := by omega
  have middleBound := C34FullColumnGaps.count full F occurs spread pos false false
    (fun no=>Bool.noConfusion no) (fun no=>Bool.noConfusion no)
  by_cases many : 4≤F.card
  · simp at middleBound
    omega
  have exactly : F.card=3 := by omega
  let i : Fin F.card := ⟨0,pos⟩
  let j : Fin F.card := ⟨1,by omega⟩
  let k : Fin F.card := ⟨F.card-1,by omega⟩
  let a := F.orderEmbOfFin rfl i
  let b := F.orderEmbOfFin rfl j
  let c := F.orderEmbOfFin rfl k
  have ha : full a := occurs _ (F.orderEmbOfFin_mem rfl i)
  have hb : full b := occurs _ (F.orderEmbOfFin_mem rfl j)
  have hc : full c := occurs _ (F.orderEmbOfFin_mem rfl k)
  have ab : a.val+5≤b.val := order_gap F spread i j (by change 0<1;omega)
  have bc : b.val+5≤c.val := order_gap F spread j k (by change 1<F.card-1;omega)
  have lim := c.isLt
  have bLeft : 5≤b.val := by omega
  have bRight : b.val+5≤p := by omega
  by_cases aLeft : 5≤a.val
  · have payment := C34FullColumnGaps.count full F occurs spread pos true false
      (fun _=>aLeft) (fun no=>Bool.noConfusion no)
    simp at payment
    omega
  by_cases cRight : c.val+5≤p
  · have payment := C34FullColumnGaps.count full F occurs spread pos false true
      (fun no=>Bool.noConfusion no) (fun _=>cRight)
    simp at payment
    omega
  by_cases farLeft : a.val+9≤b.val
  · let x : Fin (p+1) := ⟨a.val+1,by omega⟩
    have keep : x∈C36Q3Keep.kept full := by
      apply keep_of_near a _ ha <;> dsimp [x] <;> omega
    exact add_column full b x hb bLeft bRight (Or.inl (by dsimp [x];omega)) keep
  let x : Fin (p+1) := ⟨c.val-1,by omega⟩
  have keep : x∈C36Q3Keep.kept full := by
    apply keep_of_near c _ hc <;> dsimp [x] <;> omega
  exact add_column full b x hb bLeft bRight (Or.inr (by dsimp [x];omega)) keep

#print axioms ten
#print axioms eleven
end Erdos556External.C34Q3AnchorQuota
