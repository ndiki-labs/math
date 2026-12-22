module
import all C12ExteriorGeodesic
import all C12TwoCliqueEars

/-! Christian Hissibini, private. A shortest actual exterior path opens
to an ear. Its length is at least ten once the long and short ear
exclusions are applied. -/
namespace Erdos556External.C12ExteriorEar

open RamseyC12 SimpleGraph C12CliqueEar C12ExteriorGeodesic
set_option autoImplicit false

private abbrev Connection {n r : Nat} (G : Graph n) (f : Fin r→Fin n)
    (removed : Set (Fin n)) (reserved : Set (Fin r)) :=
  MinimumConnection ((physicalGraph G).induce removedᶜ) (fun u j=>G.adj u.val (f j)=true) (·∉reserved)

theorem ear_of_connection {n r : Nat} {G : Graph n} {f : Fin r→Fin n}
    {removed : Set (Fin n)} {reserved : Set (Fin r)}
    (C : Connection G f removed reserved) (hidden : ∀ i,f i∈removed) :
    ∃ E : Ear G f (C.walk.length+1) (by omega), E.start∉reserved ∧
      (∀ i,(E.interior i)∉removed) := by
  obtain ⟨_,a,b,available,first,last,different⟩ := C.pair
  let p := C.walk
  let vertex (i : Fin (p.length+1)) : Fin n := (p.getVert i.val).val
  have once : Function.Injective vertex := by
    intro i j eq
    have same : p.getVert i.val=p.getVert j.val := Subtype.ext eq
    have hi := i.isLt
    have hj := j.isLt
    exact Fin.ext (C.path.getVert_injOn (by omega : i.val≤p.length) (by omega : j.val≤p.length) same)
  have outside (i : Fin (p.length+1)) (j : Fin r) : vertex i≠f j :=
    fun eq => (p.getVert i.val).property (show vertex i∈removed from eq.symm ▸ hidden j)
  have finishEq : (p.getVert p.length).val=C.y.val := congrArg Subtype.val p.getVert_length
  have startEq : (p.getVert 0).val=C.x.val := congrArg Subtype.val p.getVert_zero
  let E : Ear G f (p.length+1) (by omega) := {
    start := a
    finish := b
    different := different
    interior := vertex
    distinct := once
    outside := outside
    enters := by
      change G.adj (f a) (p.getVert 0).val=true
      rw [startEq,G.symm]
      exact first
    steps := by
      intro i j ij
      have jBound := j.isLt
      change j.val=i.val+1 at ij
      change G.adj (p.getVert i.val).val (p.getVert j.val).val=true
      rw [ij]
      exact p.adj_getVert_succ (by omega)
    leaves := by
      change G.adj (p.getVert (p.length+1-1)).val (f b)=true
      rw [Nat.add_sub_cancel_right,finishEq]
      exact last }
  exact ⟨E,available,fun i=>(p.getVert i.val).property⟩

theorem connection_length {n r : Nat} {G : Graph n} {f : Fin r→Fin n}
    (once : Function.Injective f) (clique : ∀ i j,i≠j → G.adj (f i) (f j)=true)
    (avoid : ¬ContainsC12 G) (order : 8≤r) (top : r≤10)
    {removed : Set (Fin n)} {reserved : Set (Fin r)}
    (C : Connection G f removed reserved) (hidden : ∀ i,f i∈removed)
    (shortBlocked : ∀ k : Nat,∀ kp : 1≤k,∀ E : Ear G f k kp,
      3≤k+1 → k+1≤12-r → E.start∉reserved → (∀ i,E.interior i∉removed) → False) :
    10≤C.walk.length := by
  by_contra! brief
  obtain ⟨E,available,fresh⟩ := ear_of_connection C hidden
  have positive : 1≤C.walk.length := by
    by_contra! zero
    have eq : C.walk.getVert 0=C.walk.getVert C.walk.length :=
      congrArg C.walk.getVert (by omega)
    exact C.pair.1 (C.walk.getVert_zero.symm.trans (eq.trans C.walk.getVert_length))
  by_cases low : C.walk.length+2≤12-r
  · exact shortBlocked _ _ E (by omega) (by omega) available fresh
  exact no_long_ear G f once clique avoid _ E (by omega) (by omega)

theorem no_short_ear_away_from_reserved {n r : Nat} {G : Graph n} {f : Fin r→Fin n}
    (once : Function.Injective f) (clique : ∀ i j,i≠j → G.adj (f i) (f j)=true)
    (avoid : ¬ContainsC12 G) (order : 8≤r)
    {l : Nat} (lp : 2≤l) (B : Ear G f l (by omega)) (bShort : l+1≤12-r)
    {removed : Set (Fin n)} {reserved : Set (Fin r)}
    (hidden : ∀ j,B.interior j∈removed) (first : B.start∈reserved) (last : B.finish∈reserved)
    (k : Nat) (kp : 1≤k) (E : Ear G f k kp)
    (long : 3≤k+1) (short : k+1≤12-r)
    (available : E.start∉reserved) (fresh : ∀ i,E.interior i∉removed) : False := by
  have apart (i : Fin k) (j : Fin l) : E.interior i≠B.interior j :=
    fun eq => fresh i (eq.symm ▸ hidden j)
  rcases C12TwoCliqueEars.no_two_short_ears G f once clique avoid order (by omega) lp
      E B short bShort apart with ⟨a,_⟩ | ⟨a,_⟩
  · exact available (a.symm ▸ first)
  exact available (a.symm ▸ last)

#print axioms ear_of_connection
#print axioms connection_length
#print axioms no_short_ear_away_from_reserved

end Erdos556External.C12ExteriorEar
