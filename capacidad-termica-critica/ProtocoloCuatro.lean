import Std

/-!
# Certificado de las 36 ramas, Lean 4.20.0

Ejecutar con «lean -DwarningAsError=true ProtocoloCuatro.lean».
Se enumeran las palabras de Pauli. Los pesos llevan el denominador
común 20000^n. Las potencias fraccionarias se encierran entre dos
racionales consecutivos con denominador 10^6 mediante quintas potencias.
La interpretación física y la inducción sobre el protocolo están en la nota.
-/
namespace ProtocoloCuatro

structure Link where
  next : Nat       -- los índices de la tabla van del 1 al 11
  lam : Nat        -- denominador 100000
  power : Nat      -- piso de 10^6 (lambda*g)^(19/5)
  deriving Inhabited

structure Row where
  u : Nat
  v : Nat
  w : Nat
  weight : Nat
  n : Nat
  low : Link
  high : Link
  deriving Inhabited

def rows : Array Row := #[
  ⟨2490, 2820, 4690, 100000, 4, ⟨1, 99968, 3728574⟩, ⟨2, 99981, 10139460⟩⟩,
  ⟨2116, 2993, 4891, 112467, 2, ⟨3, 99987, 4775850⟩, default⟩,
  ⟨2802, 3147, 4051, 90363, 4, ⟨4, 99994, 2995607⟩, ⟨5, 99997, 10425907⟩⟩,
  ⟨2364, 2440, 5196, 105140, 2, ⟨6, 99979, 4061764⟩, default⟩,
  ⟨2256, 3534, 4210, 103665, 2, ⟨7, 99998, 4365392⟩, default⟩,
  ⟨2401, 3121, 4478, 98283, 2, ⟨9, 99998, 3965144⟩, default⟩,
  ⟨2832, 2875, 4293, 90592, 4, ⟨4, 99998, 2931393⟩, ⟨10, 99986, 10943439⟩⟩,
  ⟨2177, 3314, 4509, 106733, 2, ⟨11, 99986, 4592872⟩, default⟩,
  ⟨2643, 2817, 4540, 93954, 4, ⟨1, 99998, 3356679⟩, ⟨8, 99919, 10534342⟩⟩,
  ⟨2251, 3138, 4611, 103719, 2, ⟨3, 99998, 4379680⟩, default⟩,
  ⟨2853, 2990, 4157, 88950, 4, ⟨4, 99998, 2886749⟩, ⟨5, 99514, 10621696⟩⟩]

def words : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => (words k).flatMap fun tail => (List.range 4).map (fun i => i :: tail)

def mask (s : String) : List Nat :=
  s.toList.map (fun c => match c with
    | 'X' => 1 | 'Z' => 2 | 'Y' => 3 | _ => 0)

def comm (e : List Nat) (s : String) : Nat :=
  ((e.zip (mask s)).filter (fun (x,y) => x != 0 && y != 0 && x != y)).length % 2

def secondCheck (a : Nat) : String := if a == 0 then "ZZII" else "IXXI"

def lastCheck (a b : Nat) : String × String × String :=
  match a,b with
  | 0,0 => ("IIZZ","IIXX","ZIIZ")
  | 0,_ => ("IIXX","IIIX","IIZZ")
  | _,0 => ("IIIX","IIXI","IZZI")
  | _,_ => ("IIXI","IIIX","ZIIZ")

def decode (e : List Nat) : Nat × Nat :=
  let label := fun (x z : String) => comm e z + 2 * comm e x
  if e.length == 2 then (comm e "XX", label "IX" "ZZ") else
  let a := comm e "XXXX"
  let b := comm e (secondCheck a)
  let (s,x,z) := lastCheck a b
  (4*a + 2*b + comm e s, label x z)

def codeOK (n : Nat) (checks : List String) (x z : String) : Bool :=
  let observables := checks ++ [x,z]
  let results := (words n).map fun e => observables.map (comm e)
  checks.length + 1 == n && observables.all (fun s => s.length == n) &&
    checks.all (fun a => observables.all (fun b => comm (mask a) b == 0)) &&
    comm (mask x) z == 1 && results.eraseDups.length == 2^(n+1)

def fourCodesOK : Bool :=
  (List.range 2).all fun a => (List.range 2).all fun b =>
    let (s,x,z) := lastCheck a b
    codeOK 4 ["XXXX", secondCheck a, s] x z

structure Atom where
  tag : Nat
  label : Nat
  mass : Nat
  moment : Nat  -- masa multiplicada por el número de identidades

def atoms (r : Row) : List Atom :=
  (words r.n).map fun e =>
    let mass := (e.map (fun c => match c with
      | 0 => 10000 | 1 => r.u | 2 => r.v | _ => r.w)).foldl (· * ·) 1
    let (tag, label) := decode e
    ⟨tag, label, mass, mass * e.count 0⟩

structure Test where
  ok : Bool
  lower : Nat
  upper : Nat

def testLeaf (allAtoms : List Atom) (tag : Nat) (link : Link) : Test :=
  let leaf := allAtoms.filter (fun a => a.tag == tag)
  let p := (leaf.map Atom.mass).sum
  let q := fun l => ((leaf.filter (fun a => a.label == l)).map Atom.mass).sum
  let labels := List.range 4
  let best := labels.foldl (fun i j => if q i < q j then j else i) 0
  let errs := (labels.filter (fun l => l != best)).map q
  let first := errs.foldl min p
  let firstTwo := errs.sum - errs.foldl max 0
  let m := (leaf.map Atom.moment).sum
  let mb := ((leaf.filter (fun a => a.label == best)).map Atom.moment).sum
  let num := link.lam * (4*mb - 2*m)
  let den := 100000 * p
  let dest := rows[link.next-1]!
  let h := link.power
  let mid := 1000000^5 * num^19
  let ok := decide (
    1 ≤ link.next ∧ link.next ≤ rows.size ∧ 0 < link.lam ∧ link.lam < 100000 ∧
    0 < p ∧ 2*q best = p ∧ errs.all (fun t => t < q best) ∧
    2*m < 4*mb ∧ 13*den < 10*num ∧
    20000*link.lam*first < dest.u * den ∧
    20000*link.lam*firstTwo < (dest.u + dest.v) * den ∧
    h^5 * den^19 ≤ mid ∧ mid < (h+1)^5 * den^19)
  ⟨ok, p * dest.weight * h, p * dest.weight * (h+1)⟩

def rowOK (r : Row) : Bool :=
  let allAtoms := atoms r
  let tags := if r.n == 2 then [0] else [0,2,4,5,6,7]
  let checks := tags.map fun k =>
    testLeaf allAtoms k (if r.n == 4 && k == 0 then r.high else r.low)
  let den := r.n * r.weight * 20000^r.n * 1000000
  decide (r.n = 2 ∨ r.n = 4) &&
    decide (0 < r.u ∧ r.u ≤ r.v ∧ r.v ≤ r.w ∧ r.u+r.v+r.w = 10000 ∧ 0 < r.weight) &&
    decide ((allAtoms.map Atom.mass).sum = 20000^r.n) &&
    checks.all Test.ok &&
    decide (1002*den < 1000*(checks.map Test.lower).sum) &&
    decide (400*(checks.map Test.upper).sum < 401*den)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem certificado : rows.toList.all rowOK = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem medidas_y_logicos : codeOK 2 ["XX"] "IX" "ZZ" && fourCodesOK := by decide +kernel

theorem comparacion_de_orden : 10*401^100 < 13*400^100 := by decide +kernel

#print axioms certificado
#print axioms medidas_y_logicos
#print axioms comparacion_de_orden

end ProtocoloCuatro
