module
import all C13CliqueEar
import all C13PathsOnDisjointSets

/-! Christian Hissibini, private. Shortest exterior routes taken among
those above the forbidden short-ear threshold, rather than among all
routes. Splicing a chord is admissible only if it preserves that threshold. -/
namespace Erdos556External.C13CliqueRestrictedEar

open RamseyC12 C12CliqueExteriorPaths C13PathsOnDisjointSets
open C12ShortCircumference (relation)
set_option autoImplicit false
set_option maxRecDepth 16384

structure Route {n r : Nat} (G : Graph n) (f : Fin r ↪ Fin n) (length : Nat) where
  x : Fin n
  y : Fin n
  a : Fin r
  b : Fin r
  distinct : a≠b
  first : G.adj x (f a)=true
  last : G.adj y (f b)=true
  path : (relation G).SimplePath length x y
  exterior : ∀ i,path.vertex i∉Set.range f

structure Shortest {n r : Nat} (G : Graph n) (f : Fin r ↪ Fin n) (minimum : Nat) where
  length : Nat
  above : minimum≤length
  route : Route G f length
  minimal : ∀ k,minimum≤k→Route G f k→length≤k

theorem recruit {n r minimum : Nat} (G : Graph n) (f : Fin r ↪ Fin n)
    (present : ∃ k,minimum≤k ∧ Nonempty (Route G f k)) : Nonempty (Shortest G f minimum) := by
  classical
  obtain ⟨above,⟨P⟩⟩ := Nat.find_spec present
  exact ⟨⟨Nat.find present,above,P,fun k room Q=>Nat.find_min' present ⟨room,⟨Q⟩⟩⟩⟩

theorem forbidden_length {n r p : Nat} (G : Graph n) (f : Fin r ↪ Fin n)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true)
    (low : 12≤r+p) (high : p≤10) (R : Route G f p) : G.ContainsCycle 13 := by
  let E : C12CliqueEar.Ear G f (p+1) (by omega) :=
    ⟨R.a,R.b,R.distinct,R.path.vertex,R.path.injective,
      (fun i j eq=>R.exterior i ⟨j,eq.symm⟩),by
        rw [R.path.first,G.symm];exact R.first,
      (fun i j h=>by
        have room := j.isLt
        let k : Fin p := ⟨i.val,by omega⟩
        have vi : k.castSucc=i := Fin.ext rfl
        have vj : k.succ=j := Fin.ext h.symm
        change (relation G).Adj (R.path.vertex i) (R.path.vertex j)
        simpa only [vi,vj] using R.path.consecutive k),
      by
        change G.adj (R.path.vertex ⟨p+1-1,by omega⟩) (f R.b)=true
        rw [show (⟨p+1-1,by omega⟩ : Fin (p+1))=Fin.last p by rfl,R.path.last]
        exact R.last⟩
  exact C13CliqueEar.cycle_of_ear G f f.injective clique (by omega) E (by omega) (by omega)

abbrev Interval {n p : Nat} {H : RamseyC9.Graph n} {x y : Fin n}
    (P : H.SimplePath p x y) (i j : Fin (p+1)) : Set (Fin n) :=
  {z | ∃ k : Fin (p+1),i.val≤k.val ∧ k.val≤j.val ∧ P.vertex k=z}

def segment {n p : Nat} {H : RamseyC9.Graph n} {x y : Fin n} (P : H.SimplePath p x y)
    (i j : Fin (p+1)) (which : i.val≤j.val) :
    On H (j.val-i.val) (P.vertex i) (P.vertex j) (Interval P i j) :=
  ⟨P.segment i j which,fun t=>
    ⟨⟨i.val+t.val,by have := t.isLt;have := j.isLt;omega⟩,
      by change i.val ≤ i.val+t.val;omega,
      by change i.val+t.val ≤ j.val;have := t.isLt;omega,rfl⟩⟩

theorem disjoint {n p : Nat} {H : RamseyC9.Graph n} {x y : Fin n} (P : H.SimplePath p x y)
    (i j k l : Fin (p+1)) (gap : j.val<k.val) :
    Disjoint (Interval P i j) (Interval P k l) := by
  apply Set.disjoint_left.mpr
  intro z ⟨a,_,upper,ea⟩ ⟨b,lower,_,eb⟩
  have eq := congrArg Fin.val (P.injective (ea.trans eb.symm))
  omega

theorem chord {n r h : Nat} {G : Graph n} {f : Fin r ↪ Fin n} (M : Shortest G f h)
    (i j : Fin (M.length+1)) (gap : i.val+2≤j.val) (long : h ≤ i.val+1+(M.length-j.val)) :
    ¬G.adj (M.route.path.vertex i) (M.route.path.vertex j)=true := by
  intro edge
  let P := M.route.path
  let first := segment P 0 i (Nat.zero_le _)
  let last := segment P j (Fin.last M.length) (Nat.le_of_lt_succ j.isLt)
  let Q := connect first last (disjoint P 0 i j (Fin.last M.length) (by omega)) edge
  have start : P.vertex (0 : Fin (M.length+1))=M.route.x := P.first
  have finish : P.vertex (Fin.last M.length)=M.route.y := P.last
  let qPath : (relation G).SimplePath (i.val+1+(M.length-j.val)) M.route.x M.route.y :=
    Q.path.reframe start finish
  have fresh (k : Fin (i.val+1+(M.length-j.val)+1)) : qPath.vertex k∉Set.range f := by
    have y : Q.path.vertex k∈Interval P 0 i∪Interval P j (Fin.last M.length) :=
      Q.contained k
    have same : qPath.vertex k=Q.path.vertex k := rfl
    rw [same]
    rcases y with ⟨t,_,_,h⟩|⟨t,_,_,h⟩ <;> exact h ▸ M.route.exterior t
  have lower := M.minimal _ long
    ⟨M.route.x,M.route.y,M.route.a,M.route.b,M.route.distinct,M.route.first,M.route.last,qPath,fresh⟩
  have bound := j.isLt
  omega

theorem no_attachment {n r h : Nat} {G : Graph n} {f : Fin r ↪ Fin n} (M : Shortest G f h)
    (i : Fin (M.length+1)) (left : h ≤ i.val) (right : h≤M.length-i.val)
    (inside : 0 < i.val ∧ i.val<M.length) :
    (attachments G f (M.route.path.vertex i)).card=0 := by
  classical
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c touch
  let R := M.route
  let P := R.path
  have contact := attached touch
  by_cases same : c=R.a
  · let Q := segment P i (Fin.last M.length) (Nat.le_of_lt_succ i.isLt)
    let actual : (relation G).SimplePath (M.length-i.val) (P.vertex i) R.y := Q.path.reframe rfl P.last
    have clean (j : Fin (M.length-i.val+1)) : actual.vertex j∉Set.range f := by
      have eq : actual.vertex j=Q.path.vertex j := rfl
      obtain ⟨k,_,_,vertex⟩ := Q.contained j
      exact (vertex.trans eq.symm) ▸ R.exterior k
    have lower := M.minimal _ right
      ⟨P.vertex i,R.y,R.a,R.b,R.distinct,same ▸ contact,R.last,actual,clean⟩
    omega
  let Q := segment P 0 i (Nat.zero_le _)
  let actual : (relation G).SimplePath i.val R.x (P.vertex i) := Q.path.reframe P.first rfl
  have clean (j : Fin (i.val+1)) : actual.vertex j∉Set.range f := by
    have eq : actual.vertex j=Q.path.vertex j := rfl
    obtain ⟨k,_,_,vertex⟩ := Q.contained j
    exact (vertex.trans eq.symm) ▸ R.exterior k
  have lower := M.minimal _ left
    ⟨R.x,P.vertex i,R.a,c,Ne.symm same,R.first,contact,actual,clean⟩
  omega

#print axioms recruit
#print axioms forbidden_length
#print axioms chord
#print axioms no_attachment
end Erdos556External.C13CliqueRestrictedEar
