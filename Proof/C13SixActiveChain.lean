module
import all C13SixThreeDeletionBudget

/-! Christian Hissibini, private. An eleven-edge path in the real
exterior cannot have live ends and at most three nonlive vertices. -/
namespace Erdos556External.C13SixActiveChain

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13CliqueSixLongBudget
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

def live {n : Nat} (G : Graph n) {f : Fin 6 ↪ Fin n} (W : Finset (Fin n)) : Finset (Fin n) :=
  W.filter (fun z=>0<(attachments G f z).card)

private theorem bridge_index {n : Nat} {G : Graph n} {f : Fin 6 ↪ Fin n}
    {W : Finset (Fin n)} {x y : Fin n} (P : On (relation G) 11 x y (↑W : Set (Fin n)))
    (room : (W\live G (f:=f) W).card≤3) :
    ∃ i : Fin 4, P.path.vertex ⟨i.val+1,by omega⟩∈live G (f:=f) W ∧
      P.path.vertex ⟨i.val+7,by omega⟩∈live G (f:=f) W := by
  classical
  by_contra! absent
  let lo (i : Fin 4) : Fin 12 := ⟨i.val+1,by omega⟩
  let hi (i : Fin 4) : Fin 12 := ⟨i.val+7,by omega⟩
  let slot (i : Fin 4) := if P.path.vertex (lo i)∈live G (f:=f) W then hi i else lo i
  have off (i : Fin 4) : P.path.vertex (slot i) ∉ live G (f:=f) W := by
    by_cases first : P.path.vertex (lo i)∈live G (f:=f) W
    · simpa [slot,first,hi] using absent i first
    simpa [slot,first] using first
  have one : Function.Injective slot := by
    intro i j eq
    apply Fin.ext
    unfold slot at eq
    split at eq <;> split at eq <;>
      have h := congrArg Fin.val eq <;> change _ = _ at h <;> simp only [lo,hi] at h <;> omega
  let chosen : Fin 4 ↪ Fin n := ⟨P.path.vertex∘slot,P.path.injective.comp one⟩
  have fits : Finset.univ.map chosen⊆W\live G (f:=f) W := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hz
    exact Finset.mem_sdiff.mpr ⟨P.contained _,off i⟩
  have count := Finset.card_le_card fits
  rw [Finset.card_map,Finset.card_univ,Fintype.card_fin] at count
  omega

theorem forbidden {n : Nat} {G : Graph n} {f : Fin 6 ↪ Fin n}
    (M : Shortest G f 6) (long : 11≤M.length) (W : Finset (Fin n))
    (out : ∀ z∈W,z∉Set.range f) (avoid : ¬G.ContainsCycle 13)
    (room : (W\live G (f:=f) W).card≤3) {x y : Fin n}
    (hx : x∈live G (f:=f) W) (hy : y∈live G (f:=f) W) :
    ¬Nonempty (On (relation G) 11 x y (↑W : Set (Fin n))) := by
  classical
  rintro ⟨P⟩
  obtain ⟨q,hlo,hhi⟩ := bridge_index P room
  let i : Fin 12 := ⟨q.val+1,by omega⟩
  let j : Fin 12 := ⟨q.val+7,by omega⟩
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (Finset.mem_filter.mp hx).2
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (Finset.mem_filter.mp hy).2
  obtain ⟨c,hc⟩ := Finset.card_pos.mp (Finset.mem_filter.mp hlo).2
  obtain ⟨d,hd⟩ := Finset.card_pos.mp (Finset.mem_filter.mp hhi).2
  have agree {i j : Fin 12} (ord : i.val≤j.val) (lo : 6≤j.val-i.val) (hi : j.val-i.val≤10)
      {a b : Fin 6} (ha : G.adj (P.path.vertex i) (f a)=true)
      (hb : G.adj (P.path.vertex j) (f b)=true) : a=b := by
    by_contra different
    let sub := segment P.path i j ord
    have outside (k : Fin (j.val-i.val+1)) : sub.path.vertex k∉Set.range f := by
      obtain ⟨t,_,_,eq⟩ := sub.contained k
      exact eq ▸ out _ (P.contained t)
    have caught := M.minimal _ lo ⟨_,_,a,b,different,ha,hb,sub.path,outside⟩
    omega
  have first : G.adj (P.path.vertex 0) (f a)=true := by
    have equal : P.path.vertex (0:Fin 12)=x := P.path.first
    rw [equal]
    exact attached ha
  have last : G.adj (P.path.vertex (Fin.last 11)) (f b)=true := by
    rw [P.path.last]
    exact attached hb
  have ac : a=d := agree (i:=0) (j:=j) (by simp) (by change 6≤q.val+7-0;omega)
    (by change q.val+7-0≤10;omega) first (attached hd)
  have cd : c=d := agree (i:=i) (j:=j) (by change q.val+1≤q.val+7;omega)
    (by change 6≤q.val+7-(q.val+1);omega) (by change q.val+7-(q.val+1)≤10;omega) (attached hc) (attached hd)
  have cb : c=b := agree (i:=i) (j:=Fin.last 11) (by change q.val+1≤11;omega)
    (by change 6≤11-(q.val+1);omega) (by change 11-(q.val+1)≤10;omega) (attached hc) last
  have eq : b=a := cb.symm.trans (cd.trans ac.symm)
  have edgeY := attached hb
  rw [eq] at edgeY
  have sep : Disjoint (↑W : Set (Fin n)) ({f a}:Set (Fin n)) := Set.disjoint_left.mpr (by
    intro z hz equal
    apply out z hz
    exact ⟨a,(Set.mem_singleton_iff.mp equal).symm⟩)
  exact avoid (closes G (connect P (cutSolo% G (f a)) sep edgeY)
    ((G.symm _ _).trans (attached ha)))

#print axioms forbidden
end Erdos556External.C13SixActiveChain

