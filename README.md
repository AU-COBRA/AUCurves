# AUCurves

AUCurves is a Rocq development of verified implementations of elliptic curves, with BLS12-381 as
the main curve. Following [Fiat Cryptography](https://github.com/mit-plv/fiat-crypto), field
arithmetic is synthesized from its specification. The extension-field tower, the Miller loop, the
final exponentiation and the group operations are written in
[bedrock2](https://github.com/mit-plv/bedrock2) and proved with its weakest-precondition calculus,
partly through [Rupicola](https://github.com/mit-plv/rupicola).
[Jasmin](https://github.com/jasmin-lang/jasmin) is the back end to x86-64 assembly.

## Main results

The bedrock2 implementation of the optimal ate pairing on BLS12-381 computes, for points on the
curve, the value of a Rocq functional pairing
([`bls12_pairing_functional_unconditional`](src/Bedrock/Field/Synthesis/Examples/BLS12_PairingFunctionalLeaves.v)).
This functional pairing is bilinear and non-degenerate on the subgroups of order r; the
[Commitments](https://github.com/SSProve/Commitments) development proves it
([`BLS12_Bilinear.v`](https://github.com/SSProve/Commitments/blob/main/theories/Concrete/Pairing/BLS12_Bilinear.v)).

For the BLS12-381 base field, the Jasmin translation of Fiat Cryptography's multiplication meets
the Fiat Cryptography contract ([`bls12_mul_fiat`](src/Jasmin/Ast/BLS12LeafFiat.v)). Under that
contract, the x86-64 code that the Jasmin compiler produces computes the field multiplication
([`bls12_mul_asm`](src/Jasmin/Ast/BLS12LeafAsm.v)). The same two theorems hold for squaring,
addition and subtraction.

## Group operations

On BLS12-381 the following bedrock2 functions return a point equal to the expected scalar
multiple of their input:
- G1 double-and-add scalar multiplication
  ([`g1_scalar_mul_closed`](src/Bedrock/BLS12_MSM_Closed.v)) and its constant-time variant
  ([`g1_scalar_mul_ct_closed`](src/Bedrock/BLS12_G1_CT_Closed.v));
- GLV scalar multiplication, which returns k₁·P + k₂·φ(P)
  ([`g1_glv_closed`](src/Bedrock/BLS12_GLV_Closed.v));
- G2 scalar multiplication, plain and constant-time
  ([`g2_scalar_mul_closed`](src/Bedrock/BLS12_G2_ScalarMul.v),
  [`g2_scalar_mul_ct_closed`](src/Bedrock/BLS12_G2_ScalarMulCT.v));
- multi-scalar multiplication in G1 ([`msm_bls12_closed`](src/Bedrock/BLS12_MSM_Closed.v)).

On P-256, wNAF scalar multiplication returns a point on the curve that is projectively equal to
k·P for 0 ≤ k < 2²⁵⁶
([`p256_wnaf_single_full`](src/Bedrock/Group/ScalarMult/P256_wNAF_Instance.v)).

## Other pairing curves

On BN254, the pairing computes the optimal ate pairing of the specification
([`bn254_pairing_dsd_optimal_correct`](src/Bedrock/BN254_PairingCorrect.v)). The theorem assumes
that the Miller loop, the final exponentiation and the point loaders meet their functional
specifications. For BLS12-377
([`BLS12_377_PairingTop.v`](src/Bedrock/Field/Synthesis/Examples/BLS12_377_PairingTop.v)) and for
the BLS24-509 Miller loop
([`bls24_miller_loop_ok`](src/Bedrock/Field/Synthesis/Examples/BLS24_509_MillerLoop_proof.v)), the
theorems state termination, memory safety, preservation of the frame and bounds on the outputs.

## Hash to curve

The `hash_to_curve` construction of [RFC 9380](https://www.rfc-editor.org/rfc/rfc9380) for G1
and G2 of BLS12-381 is specified in Gallina ([`HashToCurve.v`](src/Spec/HashToCurve.v)). The
simplified SWU map followed by the isogeny returns a point on the curve for every field element
([`map_produces_curve_points_proof`](src/Spec/HashToCurveProof.v)), and the G2 construction
returns a point on the twist
([`hash_to_curve_g2_on_curve`](src/Spec/HashToCurveProof_G2.v)).

## BLS signatures

For any pairing that satisfies the pairing laws on the subgroups of order r, a signature
verifies under the key it was made with
([`verify_correct`](src/Theory/BLS12Pairing/BLSSignature.v)). The same holds for an aggregate of
n signatures on one message
([`aggregate_verify_n_correct`](src/Theory/BLS12Pairing/BLSSignature.v)). A signature in G1 that
verifies under a key equals the signature made with that key
([`bls_signature_unique`](src/Theory/BLS12Pairing/BLSSignature.v)). Key generation is injective
on [0, r) ([`keygen_injective`](src/Theory/BLS12Pairing/BLSSignature.v)), and a signature
verifies only under the key that made it
([`wrong_key_contradiction`](src/Theory/BLS12Pairing/BLSSignature.v)). The pairing laws,
closure of G1 and G2, and the injectivity facts are hypotheses of these theorems, and the hash
function is assumed to map into G1.

## Trusted base

The theorems assume the Rocq kernel and the specifications of Fiat Cryptography and bedrock2.
`expand_message_xmd` in the hash-to-curve specification uses an axiomatized SHA-256. The Rust
crates (`*-safe-rust/`) and the deployed `.jazz` files are emitted by printers that are not
verified. The base-field leaves above, which are translated inside Rocq, are the exception.

## Further reading

- [START-HERE.md](START-HERE.md): reading order through the development.
- [INSTALL.md](INSTALL.md): toolchain and build.
- [src/Bedrock/README.md](src/Bedrock/README.md) and [src/Theory/README.md](src/Theory/README.md):
  the bedrock2 proofs and the mathematical theory.
- Rasmus Holdsbjerg-Larsen, Bas Spitters, Mikkel Milo,
  [A Verified Pipeline from a Specification Language to Optimized Safe Rust](https://popl22.sigplan.org/details/CoqPL-2022-papers/5/A-Verified-Pipeline-from-a-Specification-Language-to-Optimized-Safe-Rust),
  CoqPL 2022.
