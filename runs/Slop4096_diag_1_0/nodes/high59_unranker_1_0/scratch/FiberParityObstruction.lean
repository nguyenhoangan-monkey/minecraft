import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace
set_option maxHeartbeats 4000000

/-!
# Kernel-Verified Linear Parity Obstruction for `High59Unranker 1 0`

We exhibit 59 explicit pairs of world seeds `(w₁, w₂)` such that:
1. `decorationSeed w₁ 1 0 = decorationSeed w₂ 1 0` (full 64-bit collision, kernel `decide`),
2. their 59-bit high differences `d_k = (w₁ >> 5) ^ (w₂ >> 5)` form a basis of `GF(2)^59`.

Consequently, for **every** nonzero parity mask `m : BitVec 59`, some fiber of `D(·, 1, 0)`
contains two worlds whose target parities `gf2InnerProduct m (high59 w)` disagree.
Hence NO non-trivial GF(2) parity of `world.extractLsb' 5 59` is a function of `D` alone
(no `LUTCircuit` reading only `o` can compute it; every nonzero parity genuinely requires
nonlinear dependence on `D` or dependence on the guess `g`).
-/

def colW1List : List u64 := [
(0x499027fc24c6d9f9 : u64),
  (0x119e0d297b4325b8 : u64),
  (0xa14eb689d81852a1 : u64),
  (0x998d6ea4e802d7b8 : u64),
  (0xc476404ab39417b6 : u64),
  (0x88e6fecc7026fdc4 : u64),
  (0x44c40337e4e50cd9 : u64),
  (0x0cbbec6f74a1713b : u64),
  (0xccd285d5a8824ef8 : u64),
  (0xb73035112f610f76 : u64),
  (0x77332f27735f43fa : u64),
  (0xbdd09d4b6ed7b13d : u64),
  (0x3601737f41079068 : u64),
  (0xcce650edb9da56c2 : u64),
  (0x08cd02e758a9b49b : u64),
  (0x0c2529586baced25 : u64),
  (0x7d41ad2916ae82a6 : u64),
  (0xb72b3957785a2a11 : u64),
  (0x67239485a7425585 : u64),
  (0x97f699dd0cb76d7a : u64),
  (0x04a8afec00570fe3 : u64),
  (0x7be623bc09705d56 : u64),
  (0xc6924ea5dcb166e0 : u64),
  (0x2268fc1191041033 : u64),
  (0x9695526c84fcf853 : u64),
  (0xcb1911fb60fa632e : u64),
  (0xb9b3a5af0bf9eb19 : u64),
  (0xd267dd2315a92c05 : u64),
  (0x8858dd4d07b27bba : u64),
  (0xe369fa71076326be : u64),
  (0x9d7297ea3b4768bc : u64),
  (0x9b23dd3a982cc702 : u64),
  (0x7ce63390a462606d : u64),
  (0x3a393194faf7d876 : u64),
  (0x2810f1f1b5512f23 : u64),
  (0xab68d8c54337c026 : u64),
  (0x0a6724ed74716a07 : u64),
  (0x5c22e74119132532 : u64),
  (0x2d0d0480180c693d : u64),
  (0x6b8d73691b1209f6 : u64),
  (0x1ff977be20dac0ad : u64),
  (0x0534ae7861baec35 : u64),
  (0xb3bb3a49fc77cd4f : u64),
  (0xf066083aaba80590 : u64),
  (0xfc222cdae154e661 : u64),
  (0xfd503758151493b4 : u64),
  (0xb32148f1cc7e08c5 : u64),
  (0x5c590f50580f956b : u64),
  (0xf8f55697a261eb46 : u64),
  (0x83bb4978fc257c45 : u64),
  (0x90c783669cab8241 : u64),
  (0x8c12d5bb2cf755bd : u64),
  (0x63efa4348fbcc447 : u64),
  (0x8f2c5f7ac2602d9f : u64),
  (0xb7d429038287f9f6 : u64),
  (0x5acdd44b4fa16b4f : u64),
  (0x86db1960ac9b8dd8 : u64),
  (0xd5fe46cbd7fed319 : u64),
  (0x3ef09b859dab60ae : u64)]

def colW2List : List u64 := [
(0x45463c51eb4c79f9 : u64),
  (0x0e0c5cbb5e617ed8 : u64),
  (0x3a063cb33c7b01e1 : u64),
  (0xd4c5cfc274fb5158 : u64),
  (0x3c5408d56f7d65d6 : u64),
  (0xc8152c0618e8e484 : u64),
  (0x2df3111601d0cff9 : u64),
  (0x312e4d99a430e3db : u64),
  (0x9ba195634025f4d8 : u64),
  (0x25f1a3fe4e7864d6 : u64),
  (0xb8b84c517fc3f87a : u64),
  (0x987f57269c110fbd : u64),
  (0xe74d35d3cd6031a8 : u64),
  (0x0c81ee7c824e6522 : u64),
  (0x6f5743e456b4e1bb : u64),
  (0xdc2781c2c3c3e0a5 : u64),
  (0xa3a1fb7db68af666 : u64),
  (0x5de49e2153ef0751 : u64),
  (0x1a216c03661dda05 : u64),
  (0xe3322b54b43c8b5a : u64),
  (0x080ff3d38bd79983 : u64),
  (0x204a62b833d6c056 : u64),
  (0xdd89bc12f800ed40 : u64),
  (0x91f67cd818dc26f3 : u64),
  (0xb71dd4c127d1c6b3 : u64),
  (0xc1ca674d67e201ee : u64),
  (0xaf23ece4fa162219 : u64),
  (0x092123f7a569f305 : u64),
  (0x2739739b4cb4e53a : u64),
  (0x3117d4d0c4be817e : u64),
  (0xb5de7b44584958dc : u64),
  (0xbc1128fe05faeb62 : u64),
  (0x9d4b449da8d83e6d : u64),
  (0x6212a6469b841776 : u64),
  (0x26c80e94ad461a63 : u64),
  (0xa0a7d48892887de6 : u64),
  (0xd063913207e1a0e7 : u64),
  (0x054b43d7e6f76f52 : u64),
  (0x5cffaeb465efa83d : u64),
  (0xb839dbc24df48816 : u64),
  (0x7093ac9df04e308d : u64),
  (0xe48905b0943d93b5 : u64),
  (0xef3b08c67907206f : u64),
  (0x8dc180229489a790 : u64),
  (0xea77c9c98a4b4061 : u64),
  (0xf1eaf3bff3c7c074 : u64),
  (0x90209b2de98606e5 : u64),
  (0x698882f0e46840cb : u64),
  (0xe40ff62063904fe6 : u64),
  (0x7f3093ffd2b2d745 : u64),
  (0xe9d03a2733d82a21 : u64),
  (0xcb303495a7a7e3fd : u64),
  (0x77841c0b1d2e6c07 : u64),
  (0x4a80e76b8926dadf : u64),
  (0xbb42d1faa60e9056 : u64),
  (0xbc6a0aaf28c8496f : u64),
  (0x25620e5e2ddde358 : u64),
  (0x969b0cddda02de99 : u64),
  (0x84f4dc55d5f4df4e : u64)]

def diffVecList : List (BitVec 59) := [
(0x066b0dd6e7c5500 : BitVec 59),
  (0x0fc928c912912db : BitVec 59),
  (0x4da4451d7231a9a : BitVec 59),
  (0x26a450b34e7cc37 : BitVec 59),
  (0x7c11244fee74b93 : BitVec 59),
  (0x2079e96534670ca : BitVec 59),
  (0x349b8910f29ae19 : BitVec 59),
  (0x1ecad0fb6848c97 : BitVec 59),
  (0x2bb9885b7453dd1 : BitVec 59),
  (0x4960cb77b08cb5d : BitVec 59),
  (0x67c5b1bb064e5dc : BitVec 59),
  (0x12d7e536f9635f4 : BitVec 59),
  (0x68a623564633d0e : BitVec 59),
  (0x6033df489dca19f : BitVec 59),
  (0x33cd2081870eaa9 : BitVec 59),
  (0x6801544d543786c : BitVec 59),
  (0x6f702b2a50123a6 : BitVec 59),
  (0x7567d3bb15da96a : BitVec 59),
  (0x3e817c4360afc7c : BitVec 59),
  (0x3a625944dc45f31 : BitVec 59),
  (0x0653ae1fc5c04b3 : BitVec 59),
  (0x2dd620821d534e8 : BitVec 59),
  (0x0d8df95b9258c5d : BitVec 59),
  (0x59cf4064c4ec1b6 : BitVec 59),
  (0x10c44356d1969f7 : BitVec 59),
  (0x0569bb5b038c316 : BitVec 59),
  (0x0b4824a5f8f7e48 : BitVec 59),
  (0x6da37f6a58606f8 : BitVec 59),
  (0x57b0d76b25834f4 : BitVec 59),
  (0x693f1750e1eed3e : BitVec 59),
  (0x145676573187183 : BitVec 59),
  (0x13997ae24eeb163 : BitVec 59),
  (0x70d6bb86865d2f0 : BitVec 59),
  (0x2c15cbe930b9e78 : BitVec 59),
  (0x076c7fb28c0b9aa : BitVec 59),
  (0x05e78626e8dfdee : BitVec 59),
  (0x6d025aefb9c8657 : BitVec 59),
  (0x2cb4d24b7ff2253 : BitVec 59),
  (0x38f9551a3ef1e08 : BitVec 59),
  (0x69da5455ab7340f : BitVec 59),
  (0x37b56d91e84a781 : BitVec 59),
  (0x70ded5e47ac3bfc : BitVec 59),
  (0x2e401947c2b8769 : BitVec 59),
  (0x3ed3c40c1f90d10 : BitVec 59),
  (0x0b2af289b58fd30 : BitVec 59),
  (0x065d6273f369a9e : BitVec 59),
  (0x1180e9ee12fc071 : BitVec 59),
  (0x1ae8c6d05e33ead : BitVec 59),
  (0x0e7d505be0f8d25 : BitVec 59),
  (0x7e45ed43974bd58 : BitVec 59),
  (0x3c8bdca0d7b9d43 : BitVec 59),
  (0x2391709745a85b2 : BitVec 59),
  (0x0a35dc1fc949542 : BitVec 59),
  (0x62d65c08a5a37ba : BitVec 59),
  (0x064b7c7c9244b4d : BitVec 59),
  (0x7353ef7233b4911 : BitVec 59),
  (0x51dc8b9f40a3374 : BitVec 59),
  (0x21b2a50b06fe06c : BitVec 59),
  (0x5d0223e8242fdff : BitVec 59)]

def unitCombList : List (List Nat) := [
[1, 3, 5, 6, 7, 9, 11, 12, 14, 15, 16, 18, 19, 21, 25, 26, 29, 30, 33, 38, 40, 43, 46, 47, 48, 49, 50, 54, 55, 56],
  [0, 2, 3, 4, 5, 7, 9, 14, 15, 18, 19, 21, 22, 23, 26, 29, 30, 31, 33, 34, 35, 36, 39, 41, 43, 45, 47, 48, 49, 56, 57, 58],
  [0, 1, 2, 3, 9, 13, 14, 20, 22, 24, 25, 26, 29, 32, 33, 35, 36, 37, 41, 43, 47, 51, 52, 53, 55, 56, 57],
  [0, 4, 5, 7, 9, 10, 14, 15, 16, 17, 19, 21, 24, 25, 28, 29, 32, 35, 37, 40, 46, 47, 48, 49, 50, 51, 53, 55, 56, 58],
  [2, 3, 4, 5, 7, 8, 15, 21, 22, 27, 30, 31, 34, 35, 37, 41, 42, 43, 44, 48, 49, 51, 52, 53, 55, 56, 57, 58],
  [0, 3, 4, 5, 6, 10, 11, 12, 13, 16, 17, 18, 19, 21, 23, 24, 25, 27, 31, 32, 35, 40, 42, 45, 46, 50, 55],
  [0, 4, 5, 9, 14, 16, 17, 20, 22, 24, 26, 29, 30, 31, 32, 33, 35, 37, 41, 42, 44, 45, 49, 50, 51, 55, 56, 57],
  [0, 1, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 18, 21, 23, 24, 25, 27, 28, 29, 33, 34, 36, 37, 42, 43, 44, 47, 49, 50, 52, 57],
  [1, 5, 9, 13, 14, 25, 29, 32, 33, 34, 35, 36, 38, 42, 43, 45, 48, 49, 50, 51, 54, 56, 57, 58],
  [1, 3, 4, 6, 10, 11, 13, 14, 15, 23, 24, 27, 28, 30, 31, 35, 36, 41, 44, 45, 46, 47, 49, 51, 53, 54, 57, 58],
  [1, 4, 5, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 23, 25, 26, 27, 29, 30, 31, 40, 41, 45, 52, 53, 54],
  [0, 2, 3, 4, 6, 8, 9, 10, 11, 13, 14, 15, 16, 19, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40, 42, 43, 44, 50, 53, 56],
  [0, 1, 3, 4, 5, 10, 11, 12, 14, 20, 21, 27, 29, 31, 32, 35, 37, 39, 40, 44, 50, 56],
  [0, 1, 3, 4, 6, 7, 9, 10, 12, 15, 16, 17, 22, 27, 30, 32, 34, 36, 38, 40, 42, 43, 44, 47, 48, 50, 51, 53, 55, 56, 57, 58],
  [3, 9, 11, 12, 16, 20, 22, 23, 24, 26, 29, 32, 33, 37, 38, 40, 44, 45, 46, 48, 49, 50, 54, 55],
  [2, 3, 4, 5, 6, 7, 8, 12, 18, 19, 20, 23, 24, 27, 29, 31, 33, 34, 37, 38, 42, 43, 44, 47, 49, 50, 51, 52, 54, 56],
  [0, 2, 4, 5, 8, 12, 13, 14, 16, 18, 20, 21, 25, 28, 31, 32, 33, 34, 36, 37, 38, 41, 44, 45, 46, 48, 49, 51, 52, 54, 56, 57, 58],
  [0, 1, 3, 5, 6, 7, 8, 11, 12, 15, 20, 21, 22, 26, 28, 31, 32, 35, 36, 37, 38, 42, 44, 45, 47, 49, 51, 52, 53, 54, 55],
  [1, 3, 10, 16, 17, 19, 21, 24, 32, 33, 35, 37, 38, 45, 49, 51, 53, 54, 57],
  [2, 3, 4, 7, 10, 11, 12, 13, 14, 18, 20, 21, 22, 23, 27, 29, 30, 31, 33, 35, 37, 38, 40, 42, 43, 45, 46, 49, 52, 57, 58],
  [0, 1, 2, 4, 6, 9, 12, 13, 15, 19, 20, 21, 23, 24, 26, 29, 31, 32, 35, 38, 41, 42, 45, 48, 50, 52, 57],
  [1, 2, 5, 6, 7, 12, 13, 16, 17, 18, 21, 22, 26, 28, 29, 31, 32, 33, 35, 37, 38, 39, 40, 42, 44, 46, 48, 51, 53, 54, 56, 58],
  [1, 4, 7, 8, 10, 11, 12, 14, 17, 19, 20, 21, 24, 25, 27, 29, 31, 32, 33, 34, 36, 37, 40, 41, 44, 49, 51, 54, 55, 56, 57],
  [1, 4, 5, 7, 9, 11, 12, 14, 15, 20, 23, 24, 25, 26, 28, 32, 34, 35, 37, 38, 40, 41, 42, 43, 49, 50, 53, 55, 56],
  [0, 1, 3, 4, 5, 8, 10, 11, 14, 17, 19, 21, 22, 23, 24, 25, 28, 30, 32, 33, 34, 35, 40, 45, 46, 47, 49, 50, 52, 55, 57],
  [0, 2, 9, 10, 11, 12, 15, 16, 17, 18, 20, 21, 23, 25, 26, 29, 30, 32, 33, 36, 37, 38, 39, 43, 45, 46, 49, 50, 54, 55],
  [1, 8, 11, 12, 14, 16, 17, 18, 19, 21, 24, 26, 27, 29, 34, 36, 37, 40, 45, 47, 48, 49, 51, 55, 56, 58],
  [0, 5, 6, 9, 12, 13, 19, 22, 23, 27, 31, 32, 33, 34, 37, 39, 41, 44, 49, 50, 53, 54],
  [9, 11, 13, 14, 16, 17, 21, 23, 25, 26, 29, 31, 32, 35, 36, 38, 39, 43, 48, 53, 54, 55, 57, 58],
  [0, 1, 5, 9, 10, 11, 16, 19, 20, 21, 22, 28, 30, 31, 32, 34, 35, 36, 37, 38, 41, 42, 43, 44, 47, 49, 51, 53, 55],
  [5, 6, 8, 9, 10, 13, 16, 19, 20, 22, 23, 26, 29, 31, 32, 33, 35, 36, 37, 43, 44, 47, 48, 49, 50, 52, 54, 56, 57],
  [3, 4, 6, 8, 12, 15, 19, 20, 21, 22, 23, 25, 27, 28, 30, 31, 32, 35, 38, 39, 40, 42, 46, 49, 50, 51, 54, 55],
  [0, 4, 5, 13, 14, 16, 17, 18, 19, 20, 21, 24, 28, 30, 36, 38, 39, 40, 45, 46, 49, 50, 51, 53, 56, 57],
  [0, 1, 3, 4, 5, 8, 10, 12, 15, 18, 20, 22, 23, 25, 28, 32, 34, 39, 40, 41, 45, 46, 47, 49, 52, 57],
  [0, 1, 5, 8, 9, 10, 16, 17, 18, 19, 22, 24, 26, 28, 32, 34, 36, 37, 38, 39, 42, 43, 48, 49, 51, 54, 56],
  [0, 2, 4, 6, 13, 15, 17, 18, 19, 21, 22, 23, 24, 25, 27, 30, 33, 35, 36, 39, 41, 43, 44, 46, 50, 51, 54, 55, 57, 58],
  [4, 5, 9, 10, 12, 13, 14, 16, 18, 20, 21, 23, 24, 28, 29, 31, 35, 41, 42, 43, 48, 50, 52, 54, 56, 58],
  [1, 3, 5, 7, 9, 10, 11, 12, 13, 17, 19, 21, 22, 23, 24, 25, 28, 31, 32, 33, 38, 39, 40, 41, 43, 44, 48, 50, 54, 55, 57, 58],
  [1, 2, 3, 4, 9, 10, 13, 14, 15, 17, 19, 22, 23, 25, 33, 39, 40, 42, 43, 46, 47, 49, 51, 54, 57],
  [2, 3, 4, 7, 9, 11, 12, 14, 15, 16, 17, 20, 22, 23, 25, 26, 29, 34, 36, 37, 38, 39, 41, 43, 47, 50, 51, 52, 53, 54, 57, 58],
  [4, 6, 10, 12, 19, 23, 24, 25, 27, 28, 31, 34, 35, 37, 39, 40, 45, 47, 48, 54, 57, 58],
  [1, 2, 3, 7, 11, 13, 14, 16, 17, 19, 20, 21, 23, 24, 25, 32, 34, 37, 38, 40, 42, 45, 46, 48, 50, 51],
  [1, 3, 6, 7, 12, 13, 14, 15, 17, 18, 20, 21, 22, 25, 27, 29, 31, 33, 35, 36, 37, 39, 42, 43, 44, 46, 47, 50, 51, 57],
  [0, 3, 6, 7, 8, 9, 11, 12, 13, 14, 16, 18, 19, 20, 21, 22, 26, 27, 32, 35, 37, 38, 43, 44, 46, 47, 49, 50, 51, 52, 55, 56, 57, 58],
  [0, 2, 4, 5, 6, 8, 9, 10, 11, 13, 18, 19, 20, 21, 24, 25, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 41, 43, 44, 45, 46, 47, 50, 51, 58],
  [1, 2, 3, 5, 7, 8, 13, 14, 15, 19, 21, 22, 23, 25, 27, 28, 30, 32, 36, 37, 38, 41, 43, 46, 48, 49, 51, 52, 56, 57, 58],
  [7, 9, 12, 13, 14, 17, 18, 20, 21, 22, 23, 24, 26, 28, 30, 35, 36, 37, 39, 41, 42, 43, 48, 50, 55, 56, 58],
  [0, 2, 3, 5, 6, 15, 16, 20, 23, 28, 31, 35, 37, 39, 40, 42, 45, 47, 48, 52, 54, 55, 56],
  [1, 3, 4, 5, 7, 8, 11, 13, 15, 18, 21, 22, 23, 24, 25, 30, 31, 32, 33, 34, 35, 37, 38, 41, 42, 43, 47, 48, 51, 53, 56, 57],
  [1, 2, 3, 4, 5, 8, 10, 11, 12, 13, 14, 15, 18, 19, 20, 23, 24, 25, 27, 28, 30, 31, 32, 34, 35, 36, 37, 40, 42, 43, 45, 46, 48, 50, 51, 52, 55, 56, 57, 58],
  [2, 4, 9, 10, 11, 12, 14, 17, 19, 20, 22, 23, 24, 28, 29, 31, 32, 38, 40, 43, 46, 47, 48, 50, 51, 56, 57, 58],
  [0, 1, 2, 3, 7, 11, 20, 21, 23, 26, 27, 30, 31, 35, 37, 38, 39, 41, 44, 47, 52, 53, 56, 58],
  [6, 8, 10, 11, 12, 13, 17, 21, 22, 25, 27, 29, 30, 32, 33, 37, 38, 39, 41, 42, 43, 45, 46, 47, 51, 53, 55, 58],
  [1, 2, 3, 4, 5, 6, 10, 15, 17, 18, 20, 21, 23, 28, 29, 30, 31, 37, 39, 40, 41, 43, 45, 46, 48, 52, 55, 58],
  [0, 2, 5, 7, 10, 11, 13, 14, 16, 17, 21, 26, 27, 28, 34, 35, 36, 40, 41, 43, 44, 45, 48, 51, 53, 54, 55, 56, 57],
  [0, 1, 5, 8, 9, 13, 14, 15, 17, 21, 26, 28, 30, 32, 33, 38, 39, 44, 48, 51, 52, 53, 54, 56, 57, 58],
  [0, 1, 2, 6, 7, 8, 9, 12, 13, 17, 22, 23, 25, 28, 29, 33, 34, 39, 40, 43, 44, 45, 46, 48, 54, 56],
  [1, 4, 10, 11, 14, 16, 17, 18, 20, 23, 25, 27, 28, 29, 31, 36, 37, 38, 40, 42, 43, 44, 46, 47, 48, 50, 51, 53, 54],
  [0, 2, 3, 5, 6, 7, 8, 10, 11, 12, 15, 17, 18, 25, 28, 29, 30, 31, 36, 38, 40, 41, 44, 45, 48, 50, 51]]

theorem col_ok_0 : decorationSeed (colW1List.getD 0 0) 1 0 = decorationSeed (colW2List.getD 0 0) 1 0 ∧ (colW1List.getD 0 0) ≠ (colW2List.getD 0 0) := by decide
theorem col_ok_1 : decorationSeed (colW1List.getD 1 0) 1 0 = decorationSeed (colW2List.getD 1 0) 1 0 ∧ (colW1List.getD 1 0) ≠ (colW2List.getD 1 0) := by decide
theorem col_ok_2 : decorationSeed (colW1List.getD 2 0) 1 0 = decorationSeed (colW2List.getD 2 0) 1 0 ∧ (colW1List.getD 2 0) ≠ (colW2List.getD 2 0) := by decide
theorem col_ok_3 : decorationSeed (colW1List.getD 3 0) 1 0 = decorationSeed (colW2List.getD 3 0) 1 0 ∧ (colW1List.getD 3 0) ≠ (colW2List.getD 3 0) := by decide
theorem col_ok_4 : decorationSeed (colW1List.getD 4 0) 1 0 = decorationSeed (colW2List.getD 4 0) 1 0 ∧ (colW1List.getD 4 0) ≠ (colW2List.getD 4 0) := by decide
theorem col_ok_5 : decorationSeed (colW1List.getD 5 0) 1 0 = decorationSeed (colW2List.getD 5 0) 1 0 ∧ (colW1List.getD 5 0) ≠ (colW2List.getD 5 0) := by decide
theorem col_ok_6 : decorationSeed (colW1List.getD 6 0) 1 0 = decorationSeed (colW2List.getD 6 0) 1 0 ∧ (colW1List.getD 6 0) ≠ (colW2List.getD 6 0) := by decide
theorem col_ok_7 : decorationSeed (colW1List.getD 7 0) 1 0 = decorationSeed (colW2List.getD 7 0) 1 0 ∧ (colW1List.getD 7 0) ≠ (colW2List.getD 7 0) := by decide
theorem col_ok_8 : decorationSeed (colW1List.getD 8 0) 1 0 = decorationSeed (colW2List.getD 8 0) 1 0 ∧ (colW1List.getD 8 0) ≠ (colW2List.getD 8 0) := by decide
theorem col_ok_9 : decorationSeed (colW1List.getD 9 0) 1 0 = decorationSeed (colW2List.getD 9 0) 1 0 ∧ (colW1List.getD 9 0) ≠ (colW2List.getD 9 0) := by decide
theorem col_ok_10 : decorationSeed (colW1List.getD 10 0) 1 0 = decorationSeed (colW2List.getD 10 0) 1 0 ∧ (colW1List.getD 10 0) ≠ (colW2List.getD 10 0) := by decide
theorem col_ok_11 : decorationSeed (colW1List.getD 11 0) 1 0 = decorationSeed (colW2List.getD 11 0) 1 0 ∧ (colW1List.getD 11 0) ≠ (colW2List.getD 11 0) := by decide
theorem col_ok_12 : decorationSeed (colW1List.getD 12 0) 1 0 = decorationSeed (colW2List.getD 12 0) 1 0 ∧ (colW1List.getD 12 0) ≠ (colW2List.getD 12 0) := by decide
theorem col_ok_13 : decorationSeed (colW1List.getD 13 0) 1 0 = decorationSeed (colW2List.getD 13 0) 1 0 ∧ (colW1List.getD 13 0) ≠ (colW2List.getD 13 0) := by decide
theorem col_ok_14 : decorationSeed (colW1List.getD 14 0) 1 0 = decorationSeed (colW2List.getD 14 0) 1 0 ∧ (colW1List.getD 14 0) ≠ (colW2List.getD 14 0) := by decide
theorem col_ok_15 : decorationSeed (colW1List.getD 15 0) 1 0 = decorationSeed (colW2List.getD 15 0) 1 0 ∧ (colW1List.getD 15 0) ≠ (colW2List.getD 15 0) := by decide
theorem col_ok_16 : decorationSeed (colW1List.getD 16 0) 1 0 = decorationSeed (colW2List.getD 16 0) 1 0 ∧ (colW1List.getD 16 0) ≠ (colW2List.getD 16 0) := by decide
theorem col_ok_17 : decorationSeed (colW1List.getD 17 0) 1 0 = decorationSeed (colW2List.getD 17 0) 1 0 ∧ (colW1List.getD 17 0) ≠ (colW2List.getD 17 0) := by decide
theorem col_ok_18 : decorationSeed (colW1List.getD 18 0) 1 0 = decorationSeed (colW2List.getD 18 0) 1 0 ∧ (colW1List.getD 18 0) ≠ (colW2List.getD 18 0) := by decide
theorem col_ok_19 : decorationSeed (colW1List.getD 19 0) 1 0 = decorationSeed (colW2List.getD 19 0) 1 0 ∧ (colW1List.getD 19 0) ≠ (colW2List.getD 19 0) := by decide
theorem col_ok_20 : decorationSeed (colW1List.getD 20 0) 1 0 = decorationSeed (colW2List.getD 20 0) 1 0 ∧ (colW1List.getD 20 0) ≠ (colW2List.getD 20 0) := by decide
theorem col_ok_21 : decorationSeed (colW1List.getD 21 0) 1 0 = decorationSeed (colW2List.getD 21 0) 1 0 ∧ (colW1List.getD 21 0) ≠ (colW2List.getD 21 0) := by decide
theorem col_ok_22 : decorationSeed (colW1List.getD 22 0) 1 0 = decorationSeed (colW2List.getD 22 0) 1 0 ∧ (colW1List.getD 22 0) ≠ (colW2List.getD 22 0) := by decide
theorem col_ok_23 : decorationSeed (colW1List.getD 23 0) 1 0 = decorationSeed (colW2List.getD 23 0) 1 0 ∧ (colW1List.getD 23 0) ≠ (colW2List.getD 23 0) := by decide
theorem col_ok_24 : decorationSeed (colW1List.getD 24 0) 1 0 = decorationSeed (colW2List.getD 24 0) 1 0 ∧ (colW1List.getD 24 0) ≠ (colW2List.getD 24 0) := by decide
theorem col_ok_25 : decorationSeed (colW1List.getD 25 0) 1 0 = decorationSeed (colW2List.getD 25 0) 1 0 ∧ (colW1List.getD 25 0) ≠ (colW2List.getD 25 0) := by decide
theorem col_ok_26 : decorationSeed (colW1List.getD 26 0) 1 0 = decorationSeed (colW2List.getD 26 0) 1 0 ∧ (colW1List.getD 26 0) ≠ (colW2List.getD 26 0) := by decide
theorem col_ok_27 : decorationSeed (colW1List.getD 27 0) 1 0 = decorationSeed (colW2List.getD 27 0) 1 0 ∧ (colW1List.getD 27 0) ≠ (colW2List.getD 27 0) := by decide
theorem col_ok_28 : decorationSeed (colW1List.getD 28 0) 1 0 = decorationSeed (colW2List.getD 28 0) 1 0 ∧ (colW1List.getD 28 0) ≠ (colW2List.getD 28 0) := by decide
theorem col_ok_29 : decorationSeed (colW1List.getD 29 0) 1 0 = decorationSeed (colW2List.getD 29 0) 1 0 ∧ (colW1List.getD 29 0) ≠ (colW2List.getD 29 0) := by decide
theorem col_ok_30 : decorationSeed (colW1List.getD 30 0) 1 0 = decorationSeed (colW2List.getD 30 0) 1 0 ∧ (colW1List.getD 30 0) ≠ (colW2List.getD 30 0) := by decide
theorem col_ok_31 : decorationSeed (colW1List.getD 31 0) 1 0 = decorationSeed (colW2List.getD 31 0) 1 0 ∧ (colW1List.getD 31 0) ≠ (colW2List.getD 31 0) := by decide
theorem col_ok_32 : decorationSeed (colW1List.getD 32 0) 1 0 = decorationSeed (colW2List.getD 32 0) 1 0 ∧ (colW1List.getD 32 0) ≠ (colW2List.getD 32 0) := by decide
theorem col_ok_33 : decorationSeed (colW1List.getD 33 0) 1 0 = decorationSeed (colW2List.getD 33 0) 1 0 ∧ (colW1List.getD 33 0) ≠ (colW2List.getD 33 0) := by decide
theorem col_ok_34 : decorationSeed (colW1List.getD 34 0) 1 0 = decorationSeed (colW2List.getD 34 0) 1 0 ∧ (colW1List.getD 34 0) ≠ (colW2List.getD 34 0) := by decide
theorem col_ok_35 : decorationSeed (colW1List.getD 35 0) 1 0 = decorationSeed (colW2List.getD 35 0) 1 0 ∧ (colW1List.getD 35 0) ≠ (colW2List.getD 35 0) := by decide
theorem col_ok_36 : decorationSeed (colW1List.getD 36 0) 1 0 = decorationSeed (colW2List.getD 36 0) 1 0 ∧ (colW1List.getD 36 0) ≠ (colW2List.getD 36 0) := by decide
theorem col_ok_37 : decorationSeed (colW1List.getD 37 0) 1 0 = decorationSeed (colW2List.getD 37 0) 1 0 ∧ (colW1List.getD 37 0) ≠ (colW2List.getD 37 0) := by decide
theorem col_ok_38 : decorationSeed (colW1List.getD 38 0) 1 0 = decorationSeed (colW2List.getD 38 0) 1 0 ∧ (colW1List.getD 38 0) ≠ (colW2List.getD 38 0) := by decide
theorem col_ok_39 : decorationSeed (colW1List.getD 39 0) 1 0 = decorationSeed (colW2List.getD 39 0) 1 0 ∧ (colW1List.getD 39 0) ≠ (colW2List.getD 39 0) := by decide
theorem col_ok_40 : decorationSeed (colW1List.getD 40 0) 1 0 = decorationSeed (colW2List.getD 40 0) 1 0 ∧ (colW1List.getD 40 0) ≠ (colW2List.getD 40 0) := by decide
theorem col_ok_41 : decorationSeed (colW1List.getD 41 0) 1 0 = decorationSeed (colW2List.getD 41 0) 1 0 ∧ (colW1List.getD 41 0) ≠ (colW2List.getD 41 0) := by decide
theorem col_ok_42 : decorationSeed (colW1List.getD 42 0) 1 0 = decorationSeed (colW2List.getD 42 0) 1 0 ∧ (colW1List.getD 42 0) ≠ (colW2List.getD 42 0) := by decide
theorem col_ok_43 : decorationSeed (colW1List.getD 43 0) 1 0 = decorationSeed (colW2List.getD 43 0) 1 0 ∧ (colW1List.getD 43 0) ≠ (colW2List.getD 43 0) := by decide
theorem col_ok_44 : decorationSeed (colW1List.getD 44 0) 1 0 = decorationSeed (colW2List.getD 44 0) 1 0 ∧ (colW1List.getD 44 0) ≠ (colW2List.getD 44 0) := by decide
theorem col_ok_45 : decorationSeed (colW1List.getD 45 0) 1 0 = decorationSeed (colW2List.getD 45 0) 1 0 ∧ (colW1List.getD 45 0) ≠ (colW2List.getD 45 0) := by decide
theorem col_ok_46 : decorationSeed (colW1List.getD 46 0) 1 0 = decorationSeed (colW2List.getD 46 0) 1 0 ∧ (colW1List.getD 46 0) ≠ (colW2List.getD 46 0) := by decide
theorem col_ok_47 : decorationSeed (colW1List.getD 47 0) 1 0 = decorationSeed (colW2List.getD 47 0) 1 0 ∧ (colW1List.getD 47 0) ≠ (colW2List.getD 47 0) := by decide
theorem col_ok_48 : decorationSeed (colW1List.getD 48 0) 1 0 = decorationSeed (colW2List.getD 48 0) 1 0 ∧ (colW1List.getD 48 0) ≠ (colW2List.getD 48 0) := by decide
theorem col_ok_49 : decorationSeed (colW1List.getD 49 0) 1 0 = decorationSeed (colW2List.getD 49 0) 1 0 ∧ (colW1List.getD 49 0) ≠ (colW2List.getD 49 0) := by decide
theorem col_ok_50 : decorationSeed (colW1List.getD 50 0) 1 0 = decorationSeed (colW2List.getD 50 0) 1 0 ∧ (colW1List.getD 50 0) ≠ (colW2List.getD 50 0) := by decide
theorem col_ok_51 : decorationSeed (colW1List.getD 51 0) 1 0 = decorationSeed (colW2List.getD 51 0) 1 0 ∧ (colW1List.getD 51 0) ≠ (colW2List.getD 51 0) := by decide
theorem col_ok_52 : decorationSeed (colW1List.getD 52 0) 1 0 = decorationSeed (colW2List.getD 52 0) 1 0 ∧ (colW1List.getD 52 0) ≠ (colW2List.getD 52 0) := by decide
theorem col_ok_53 : decorationSeed (colW1List.getD 53 0) 1 0 = decorationSeed (colW2List.getD 53 0) 1 0 ∧ (colW1List.getD 53 0) ≠ (colW2List.getD 53 0) := by decide
theorem col_ok_54 : decorationSeed (colW1List.getD 54 0) 1 0 = decorationSeed (colW2List.getD 54 0) 1 0 ∧ (colW1List.getD 54 0) ≠ (colW2List.getD 54 0) := by decide
theorem col_ok_55 : decorationSeed (colW1List.getD 55 0) 1 0 = decorationSeed (colW2List.getD 55 0) 1 0 ∧ (colW1List.getD 55 0) ≠ (colW2List.getD 55 0) := by decide
theorem col_ok_56 : decorationSeed (colW1List.getD 56 0) 1 0 = decorationSeed (colW2List.getD 56 0) 1 0 ∧ (colW1List.getD 56 0) ≠ (colW2List.getD 56 0) := by decide
theorem col_ok_57 : decorationSeed (colW1List.getD 57 0) 1 0 = decorationSeed (colW2List.getD 57 0) 1 0 ∧ (colW1List.getD 57 0) ≠ (colW2List.getD 57 0) := by decide
theorem col_ok_58 : decorationSeed (colW1List.getD 58 0) 1 0 = decorationSeed (colW2List.getD 58 0) 1 0 ∧ (colW1List.getD 58 0) ≠ (colW2List.getD 58 0) := by decide
theorem diff_ok_0 : diffVecList.getD 0 0 = (colW1List.getD 0 0).extractLsb' 5 59 ^^^ (colW2List.getD 0 0).extractLsb' 5 59 := by decide
theorem diff_ok_1 : diffVecList.getD 1 0 = (colW1List.getD 1 0).extractLsb' 5 59 ^^^ (colW2List.getD 1 0).extractLsb' 5 59 := by decide
theorem diff_ok_2 : diffVecList.getD 2 0 = (colW1List.getD 2 0).extractLsb' 5 59 ^^^ (colW2List.getD 2 0).extractLsb' 5 59 := by decide
theorem diff_ok_3 : diffVecList.getD 3 0 = (colW1List.getD 3 0).extractLsb' 5 59 ^^^ (colW2List.getD 3 0).extractLsb' 5 59 := by decide
theorem diff_ok_4 : diffVecList.getD 4 0 = (colW1List.getD 4 0).extractLsb' 5 59 ^^^ (colW2List.getD 4 0).extractLsb' 5 59 := by decide
theorem diff_ok_5 : diffVecList.getD 5 0 = (colW1List.getD 5 0).extractLsb' 5 59 ^^^ (colW2List.getD 5 0).extractLsb' 5 59 := by decide
theorem diff_ok_6 : diffVecList.getD 6 0 = (colW1List.getD 6 0).extractLsb' 5 59 ^^^ (colW2List.getD 6 0).extractLsb' 5 59 := by decide
theorem diff_ok_7 : diffVecList.getD 7 0 = (colW1List.getD 7 0).extractLsb' 5 59 ^^^ (colW2List.getD 7 0).extractLsb' 5 59 := by decide
theorem diff_ok_8 : diffVecList.getD 8 0 = (colW1List.getD 8 0).extractLsb' 5 59 ^^^ (colW2List.getD 8 0).extractLsb' 5 59 := by decide
theorem diff_ok_9 : diffVecList.getD 9 0 = (colW1List.getD 9 0).extractLsb' 5 59 ^^^ (colW2List.getD 9 0).extractLsb' 5 59 := by decide
theorem diff_ok_10 : diffVecList.getD 10 0 = (colW1List.getD 10 0).extractLsb' 5 59 ^^^ (colW2List.getD 10 0).extractLsb' 5 59 := by decide
theorem diff_ok_11 : diffVecList.getD 11 0 = (colW1List.getD 11 0).extractLsb' 5 59 ^^^ (colW2List.getD 11 0).extractLsb' 5 59 := by decide
theorem diff_ok_12 : diffVecList.getD 12 0 = (colW1List.getD 12 0).extractLsb' 5 59 ^^^ (colW2List.getD 12 0).extractLsb' 5 59 := by decide
theorem diff_ok_13 : diffVecList.getD 13 0 = (colW1List.getD 13 0).extractLsb' 5 59 ^^^ (colW2List.getD 13 0).extractLsb' 5 59 := by decide
theorem diff_ok_14 : diffVecList.getD 14 0 = (colW1List.getD 14 0).extractLsb' 5 59 ^^^ (colW2List.getD 14 0).extractLsb' 5 59 := by decide
theorem diff_ok_15 : diffVecList.getD 15 0 = (colW1List.getD 15 0).extractLsb' 5 59 ^^^ (colW2List.getD 15 0).extractLsb' 5 59 := by decide
theorem diff_ok_16 : diffVecList.getD 16 0 = (colW1List.getD 16 0).extractLsb' 5 59 ^^^ (colW2List.getD 16 0).extractLsb' 5 59 := by decide
theorem diff_ok_17 : diffVecList.getD 17 0 = (colW1List.getD 17 0).extractLsb' 5 59 ^^^ (colW2List.getD 17 0).extractLsb' 5 59 := by decide
theorem diff_ok_18 : diffVecList.getD 18 0 = (colW1List.getD 18 0).extractLsb' 5 59 ^^^ (colW2List.getD 18 0).extractLsb' 5 59 := by decide
theorem diff_ok_19 : diffVecList.getD 19 0 = (colW1List.getD 19 0).extractLsb' 5 59 ^^^ (colW2List.getD 19 0).extractLsb' 5 59 := by decide
theorem diff_ok_20 : diffVecList.getD 20 0 = (colW1List.getD 20 0).extractLsb' 5 59 ^^^ (colW2List.getD 20 0).extractLsb' 5 59 := by decide
theorem diff_ok_21 : diffVecList.getD 21 0 = (colW1List.getD 21 0).extractLsb' 5 59 ^^^ (colW2List.getD 21 0).extractLsb' 5 59 := by decide
theorem diff_ok_22 : diffVecList.getD 22 0 = (colW1List.getD 22 0).extractLsb' 5 59 ^^^ (colW2List.getD 22 0).extractLsb' 5 59 := by decide
theorem diff_ok_23 : diffVecList.getD 23 0 = (colW1List.getD 23 0).extractLsb' 5 59 ^^^ (colW2List.getD 23 0).extractLsb' 5 59 := by decide
theorem diff_ok_24 : diffVecList.getD 24 0 = (colW1List.getD 24 0).extractLsb' 5 59 ^^^ (colW2List.getD 24 0).extractLsb' 5 59 := by decide
theorem diff_ok_25 : diffVecList.getD 25 0 = (colW1List.getD 25 0).extractLsb' 5 59 ^^^ (colW2List.getD 25 0).extractLsb' 5 59 := by decide
theorem diff_ok_26 : diffVecList.getD 26 0 = (colW1List.getD 26 0).extractLsb' 5 59 ^^^ (colW2List.getD 26 0).extractLsb' 5 59 := by decide
theorem diff_ok_27 : diffVecList.getD 27 0 = (colW1List.getD 27 0).extractLsb' 5 59 ^^^ (colW2List.getD 27 0).extractLsb' 5 59 := by decide
theorem diff_ok_28 : diffVecList.getD 28 0 = (colW1List.getD 28 0).extractLsb' 5 59 ^^^ (colW2List.getD 28 0).extractLsb' 5 59 := by decide
theorem diff_ok_29 : diffVecList.getD 29 0 = (colW1List.getD 29 0).extractLsb' 5 59 ^^^ (colW2List.getD 29 0).extractLsb' 5 59 := by decide
theorem diff_ok_30 : diffVecList.getD 30 0 = (colW1List.getD 30 0).extractLsb' 5 59 ^^^ (colW2List.getD 30 0).extractLsb' 5 59 := by decide
theorem diff_ok_31 : diffVecList.getD 31 0 = (colW1List.getD 31 0).extractLsb' 5 59 ^^^ (colW2List.getD 31 0).extractLsb' 5 59 := by decide
theorem diff_ok_32 : diffVecList.getD 32 0 = (colW1List.getD 32 0).extractLsb' 5 59 ^^^ (colW2List.getD 32 0).extractLsb' 5 59 := by decide
theorem diff_ok_33 : diffVecList.getD 33 0 = (colW1List.getD 33 0).extractLsb' 5 59 ^^^ (colW2List.getD 33 0).extractLsb' 5 59 := by decide
theorem diff_ok_34 : diffVecList.getD 34 0 = (colW1List.getD 34 0).extractLsb' 5 59 ^^^ (colW2List.getD 34 0).extractLsb' 5 59 := by decide
theorem diff_ok_35 : diffVecList.getD 35 0 = (colW1List.getD 35 0).extractLsb' 5 59 ^^^ (colW2List.getD 35 0).extractLsb' 5 59 := by decide
theorem diff_ok_36 : diffVecList.getD 36 0 = (colW1List.getD 36 0).extractLsb' 5 59 ^^^ (colW2List.getD 36 0).extractLsb' 5 59 := by decide
theorem diff_ok_37 : diffVecList.getD 37 0 = (colW1List.getD 37 0).extractLsb' 5 59 ^^^ (colW2List.getD 37 0).extractLsb' 5 59 := by decide
theorem diff_ok_38 : diffVecList.getD 38 0 = (colW1List.getD 38 0).extractLsb' 5 59 ^^^ (colW2List.getD 38 0).extractLsb' 5 59 := by decide
theorem diff_ok_39 : diffVecList.getD 39 0 = (colW1List.getD 39 0).extractLsb' 5 59 ^^^ (colW2List.getD 39 0).extractLsb' 5 59 := by decide
theorem diff_ok_40 : diffVecList.getD 40 0 = (colW1List.getD 40 0).extractLsb' 5 59 ^^^ (colW2List.getD 40 0).extractLsb' 5 59 := by decide
theorem diff_ok_41 : diffVecList.getD 41 0 = (colW1List.getD 41 0).extractLsb' 5 59 ^^^ (colW2List.getD 41 0).extractLsb' 5 59 := by decide
theorem diff_ok_42 : diffVecList.getD 42 0 = (colW1List.getD 42 0).extractLsb' 5 59 ^^^ (colW2List.getD 42 0).extractLsb' 5 59 := by decide
theorem diff_ok_43 : diffVecList.getD 43 0 = (colW1List.getD 43 0).extractLsb' 5 59 ^^^ (colW2List.getD 43 0).extractLsb' 5 59 := by decide
theorem diff_ok_44 : diffVecList.getD 44 0 = (colW1List.getD 44 0).extractLsb' 5 59 ^^^ (colW2List.getD 44 0).extractLsb' 5 59 := by decide
theorem diff_ok_45 : diffVecList.getD 45 0 = (colW1List.getD 45 0).extractLsb' 5 59 ^^^ (colW2List.getD 45 0).extractLsb' 5 59 := by decide
theorem diff_ok_46 : diffVecList.getD 46 0 = (colW1List.getD 46 0).extractLsb' 5 59 ^^^ (colW2List.getD 46 0).extractLsb' 5 59 := by decide
theorem diff_ok_47 : diffVecList.getD 47 0 = (colW1List.getD 47 0).extractLsb' 5 59 ^^^ (colW2List.getD 47 0).extractLsb' 5 59 := by decide
theorem diff_ok_48 : diffVecList.getD 48 0 = (colW1List.getD 48 0).extractLsb' 5 59 ^^^ (colW2List.getD 48 0).extractLsb' 5 59 := by decide
theorem diff_ok_49 : diffVecList.getD 49 0 = (colW1List.getD 49 0).extractLsb' 5 59 ^^^ (colW2List.getD 49 0).extractLsb' 5 59 := by decide
theorem diff_ok_50 : diffVecList.getD 50 0 = (colW1List.getD 50 0).extractLsb' 5 59 ^^^ (colW2List.getD 50 0).extractLsb' 5 59 := by decide
theorem diff_ok_51 : diffVecList.getD 51 0 = (colW1List.getD 51 0).extractLsb' 5 59 ^^^ (colW2List.getD 51 0).extractLsb' 5 59 := by decide
theorem diff_ok_52 : diffVecList.getD 52 0 = (colW1List.getD 52 0).extractLsb' 5 59 ^^^ (colW2List.getD 52 0).extractLsb' 5 59 := by decide
theorem diff_ok_53 : diffVecList.getD 53 0 = (colW1List.getD 53 0).extractLsb' 5 59 ^^^ (colW2List.getD 53 0).extractLsb' 5 59 := by decide
theorem diff_ok_54 : diffVecList.getD 54 0 = (colW1List.getD 54 0).extractLsb' 5 59 ^^^ (colW2List.getD 54 0).extractLsb' 5 59 := by decide
theorem diff_ok_55 : diffVecList.getD 55 0 = (colW1List.getD 55 0).extractLsb' 5 59 ^^^ (colW2List.getD 55 0).extractLsb' 5 59 := by decide
theorem diff_ok_56 : diffVecList.getD 56 0 = (colW1List.getD 56 0).extractLsb' 5 59 ^^^ (colW2List.getD 56 0).extractLsb' 5 59 := by decide
theorem diff_ok_57 : diffVecList.getD 57 0 = (colW1List.getD 57 0).extractLsb' 5 59 ^^^ (colW2List.getD 57 0).extractLsb' 5 59 := by decide
theorem diff_ok_58 : diffVecList.getD 58 0 = (colW1List.getD 58 0).extractLsb' 5 59 ^^^ (colW2List.getD 58 0).extractLsb' 5 59 := by decide

theorem colW1_all : ∀ k : Fin 59, decorationSeed (colW1List.getD k.val 0) 1 0 =
    decorationSeed (colW2List.getD k.val 0) 1 0 := by
  intro k
  fin_cases k <;>
    first
    | exact (col_ok_0).1
    | exact (col_ok_1).1
    | exact (col_ok_2).1
    | exact (col_ok_3).1
    | exact (col_ok_4).1
    | exact (col_ok_5).1
    | exact (col_ok_6).1
    | exact (col_ok_7).1
    | exact (col_ok_8).1
    | exact (col_ok_9).1
    | exact (col_ok_10).1
    | exact (col_ok_11).1
    | exact (col_ok_12).1
    | exact (col_ok_13).1
    | exact (col_ok_14).1
    | exact (col_ok_15).1
    | exact (col_ok_16).1
    | exact (col_ok_17).1
    | exact (col_ok_18).1
    | exact (col_ok_19).1
    | exact (col_ok_20).1
    | exact (col_ok_21).1
    | exact (col_ok_22).1
    | exact (col_ok_23).1
    | exact (col_ok_24).1
    | exact (col_ok_25).1
    | exact (col_ok_26).1
    | exact (col_ok_27).1
    | exact (col_ok_28).1
    | exact (col_ok_29).1
    | exact (col_ok_30).1
    | exact (col_ok_31).1
    | exact (col_ok_32).1
    | exact (col_ok_33).1
    | exact (col_ok_34).1
    | exact (col_ok_35).1
    | exact (col_ok_36).1
    | exact (col_ok_37).1
    | exact (col_ok_38).1
    | exact (col_ok_39).1
    | exact (col_ok_40).1
    | exact (col_ok_41).1
    | exact (col_ok_42).1
    | exact (col_ok_43).1
    | exact (col_ok_44).1
    | exact (col_ok_45).1
    | exact (col_ok_46).1
    | exact (col_ok_47).1
    | exact (col_ok_48).1
    | exact (col_ok_49).1
    | exact (col_ok_50).1
    | exact (col_ok_51).1
    | exact (col_ok_52).1
    | exact (col_ok_53).1
    | exact (col_ok_54).1
    | exact (col_ok_55).1
    | exact (col_ok_56).1
    | exact (col_ok_57).1
    | exact (col_ok_58).1

theorem colW_ne_all : ∀ k : Fin 59, colW1List.getD k.val 0 ≠ colW2List.getD k.val 0 := by
  intro k
  fin_cases k <;>
    first
    | exact (col_ok_0).2
    | exact (col_ok_1).2
    | exact (col_ok_2).2
    | exact (col_ok_3).2
    | exact (col_ok_4).2
    | exact (col_ok_5).2
    | exact (col_ok_6).2
    | exact (col_ok_7).2
    | exact (col_ok_8).2
    | exact (col_ok_9).2
    | exact (col_ok_10).2
    | exact (col_ok_11).2
    | exact (col_ok_12).2
    | exact (col_ok_13).2
    | exact (col_ok_14).2
    | exact (col_ok_15).2
    | exact (col_ok_16).2
    | exact (col_ok_17).2
    | exact (col_ok_18).2
    | exact (col_ok_19).2
    | exact (col_ok_20).2
    | exact (col_ok_21).2
    | exact (col_ok_22).2
    | exact (col_ok_23).2
    | exact (col_ok_24).2
    | exact (col_ok_25).2
    | exact (col_ok_26).2
    | exact (col_ok_27).2
    | exact (col_ok_28).2
    | exact (col_ok_29).2
    | exact (col_ok_30).2
    | exact (col_ok_31).2
    | exact (col_ok_32).2
    | exact (col_ok_33).2
    | exact (col_ok_34).2
    | exact (col_ok_35).2
    | exact (col_ok_36).2
    | exact (col_ok_37).2
    | exact (col_ok_38).2
    | exact (col_ok_39).2
    | exact (col_ok_40).2
    | exact (col_ok_41).2
    | exact (col_ok_42).2
    | exact (col_ok_43).2
    | exact (col_ok_44).2
    | exact (col_ok_45).2
    | exact (col_ok_46).2
    | exact (col_ok_47).2
    | exact (col_ok_48).2
    | exact (col_ok_49).2
    | exact (col_ok_50).2
    | exact (col_ok_51).2
    | exact (col_ok_52).2
    | exact (col_ok_53).2
    | exact (col_ok_54).2
    | exact (col_ok_55).2
    | exact (col_ok_56).2
    | exact (col_ok_57).2
    | exact (col_ok_58).2

theorem diffVec_all : ∀ k : Fin 59, diffVecList.getD k.val 0 =
    (colW1List.getD k.val 0).extractLsb' 5 59 ^^^ (colW2List.getD k.val 0).extractLsb' 5 59 := by
  intro k
  fin_cases k <;>
    first
    | exact diff_ok_0
    | exact diff_ok_1
    | exact diff_ok_2
    | exact diff_ok_3
    | exact diff_ok_4
    | exact diff_ok_5
    | exact diff_ok_6
    | exact diff_ok_7
    | exact diff_ok_8
    | exact diff_ok_9
    | exact diff_ok_10
    | exact diff_ok_11
    | exact diff_ok_12
    | exact diff_ok_13
    | exact diff_ok_14
    | exact diff_ok_15
    | exact diff_ok_16
    | exact diff_ok_17
    | exact diff_ok_18
    | exact diff_ok_19
    | exact diff_ok_20
    | exact diff_ok_21
    | exact diff_ok_22
    | exact diff_ok_23
    | exact diff_ok_24
    | exact diff_ok_25
    | exact diff_ok_26
    | exact diff_ok_27
    | exact diff_ok_28
    | exact diff_ok_29
    | exact diff_ok_30
    | exact diff_ok_31
    | exact diff_ok_32
    | exact diff_ok_33
    | exact diff_ok_34
    | exact diff_ok_35
    | exact diff_ok_36
    | exact diff_ok_37
    | exact diff_ok_38
    | exact diff_ok_39
    | exact diff_ok_40
    | exact diff_ok_41
    | exact diff_ok_42
    | exact diff_ok_43
    | exact diff_ok_44
    | exact diff_ok_45
    | exact diff_ok_46
    | exact diff_ok_47
    | exact diff_ok_48
    | exact diff_ok_49
    | exact diff_ok_50
    | exact diff_ok_51
    | exact diff_ok_52
    | exact diff_ok_53
    | exact diff_ok_54
    | exact diff_ok_55
    | exact diff_ok_56
    | exact diff_ok_57
    | exact diff_ok_58

def xorBVs : List (BitVec 59) → BitVec 59
  | [] => 0
  | x :: xs => x ^^^ xorBVs xs

def diffAt (k : Nat) : BitVec 59 := diffVecList.getD k 0

def idxComb (l : List Nat) : BitVec 59 := xorBVs (l.map diffAt)

theorem unitComb_spec : ∀ j : Fin 59, idxComb (unitCombList.getD j.val []) = BitVec.twoPow 59 j.val := by
  intro j
  fin_cases j <;> decide

theorem dot_xorBVs_map (m : BitVec 59) (l : List Nat) :
    gf2InnerProduct m (xorBVs (l.map diffAt)) =
      (l.map (fun k => gf2InnerProduct m (diffAt k))).foldr (fun b acc => b ^^ acc) false := by
  induction l with
  | nil => simp [xorBVs, gf2Dot_zero_right]
  | cons k ks ih => simp [xorBVs, gf2Dot_xor_right, ih]

theorem fold_false_of_all (l : List Nat) (m : BitVec 59)
    (h : ∀ k ∈ l, gf2InnerProduct m (diffAt k) = false) :
    (l.map (fun k => gf2InnerProduct m (diffAt k))).foldr (fun b acc => b ^^ acc) false = false := by
  induction l with
  | nil => rfl
  | cons k ks ih =>
    have hk : gf2InnerProduct m (diffAt k) = false := h k List.mem_cons_self
    have hks : ∀ k' ∈ ks, gf2InnerProduct m (diffAt k') = false :=
      fun k' hk' => h k' (List.mem_cons_of_mem k hk')
    simp [hk, ih hks]

theorem exists_getLsbD_true_of_ne_zero (m : BitVec 59) (hm : m ≠ 0) :
    ∃ j : Fin 59, m.getLsbD j.val = true := by
  by_contra h
  apply hm
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi_false : m.getLsbD i = false := by
    cases hval : m.getLsbD i with
    | false => rfl
    | true => exact (h ⟨⟨i, hi⟩, hval⟩).elim
  rw [hi_false]
  simp

theorem diffAt_zero_of_ge {k : Nat} (hk : 59 ≤ k) : diffAt k = 0 := by
  have hlenk : diffVecList.length ≤ k := by
    have hlen : diffVecList.length = 59 := rfl
    omega
  simp [diffAt, List.getD_eq_getElem?_getD, hlenk]

/-- For every nonzero parity mask `m`, there is a pair index `k` whose collision
difference has `gf2InnerProduct m` equal to `true`. -/
theorem exists_index_parity_diff_true (m : BitVec 59) (hm : m ≠ 0) :
    ∃ k : Fin 59, gf2InnerProduct m (diffAt k.val) = true := by
  obtain ⟨j, hj⟩ := exists_getLsbD_true_of_ne_zero m hm
  by_cases hex : ∃ k : Fin 59, gf2InnerProduct m (diffAt k.val) = true
  · exact hex
  · exfalso
    have hall : ∀ k : Nat, gf2InnerProduct m (diffAt k) = false := by
      intro k
      by_cases hk : k < 59
      · cases hval : gf2InnerProduct m (diffAt k) with
        | false => rfl
        | true => exact (hex ⟨⟨k, hk⟩, by simp [hval]⟩).elim
      · rw [diffAt_zero_of_ge (by omega)]
        exact gf2Dot_zero_right m
    have hdot := gf2Dot_unit_right m j
    rw [← unitComb_spec j] at hdot
    rw [idxComb, dot_xorBVs_map] at hdot
    have hfold := fold_false_of_all (unitCombList.getD j.val []) m (fun k _ => hall k)
    rw [hfold] at hdot
    rw [hj] at hdot
    exact Bool.false_ne_true hdot

/-- **Fiber parity obstruction**: for every nonzero GF(2) parity mask `m` of the 59
target bits, some fiber of `D(·, 1, 0)` contains two worlds with different `m`-parities. -/
theorem exists_colliding_pair_diff_parity (m : BitVec 59) (hm : m ≠ 0) :
    ∃ w₁ w₂ : u64,
      decorationSeed w₁ 1 0 = decorationSeed w₂ 1 0 ∧
      w₁ ≠ w₂ ∧
      gf2InnerProduct m (w₁.extractLsb' 5 59) ≠ gf2InnerProduct m (w₂.extractLsb' 5 59) := by
  obtain ⟨k, hk⟩ := exists_index_parity_diff_true m hm
  refine ⟨colW1List.getD k.val 0, colW2List.getD k.val 0, colW1_all k, colW_ne_all k, ?_⟩
  have hd := diffVec_all k
  rw [diffAt] at hk
  rw [hd] at hk
  rw [gf2Dot_xor_right] at hk
  intro heq
  rw [heq, Bool.xor_self] at hk
  exact Bool.false_ne_true hk

/-- No function of `D` alone (and hence no circuit reading only `o`) computes any
nonzero parity of `world.extractLsb' 5 59` on all worlds. -/
theorem no_function_of_D_computes_parity (m : BitVec 59) (hm : m ≠ 0) :
    ¬ ∃ f : u64 → Bool, ∀ w : u64, f (decorationSeed w 1 0) =
      gf2InnerProduct m (w.extractLsb' 5 59) := by
  rintro ⟨f, hf⟩
  obtain ⟨w₁, w₂, hD, _, hne⟩ := exists_colliding_pair_diff_parity m hm
  apply hne
  rw [← hf w₁, ← hf w₂, hD]

#print axioms exists_colliding_pair_diff_parity
#print axioms no_function_of_D_computes_parity

open Cslib.Circuits

/-- Unconditional (any gate count) impossibility for a zero-guess circuit reading only `o`:
for every nonzero mask `m`, no `LUTCircuit 64 1` computes `gf2InnerProduct m (high59 w)` from `o`. -/
theorem no_lutCircuit64_computes_parity (m : BitVec 59) (hm : m ≠ 0) :
    ¬ ∃ c : LUTCircuit 64 1, ∀ w : u64,
        c.eval affineLUTInterp (fun i => (decorationSeed w 1 0).getLsbD i) 0 =
          gf2InnerProduct m (w.extractLsb' 5 59) := by
  rintro ⟨c, hc⟩
  apply no_function_of_D_computes_parity m hm
  exact ⟨fun o => c.eval affineLUTInterp (fun i => o.getLsbD i) 0, hc⟩

/-- At most one guess (`rs.prod ≤ 1`) cannot unrank `high59` at any gate budget:
two worlds in the explicit colliding fiber would force the unique output to equal two
distinct 59-bit values. -/
theorem no_unit_guess_unranker :
    ¬ ∃ (rs : List Nat) (cHigh : LUTCircuit (64 + digitWidth rs) 59),
      rs.prod ≤ 1 ∧
      ∀ world : u64, ∃ g : Fin rs.prod,
        bvOfFn (cHigh.eval affineLUTInterp
          (inputWires rs (decorationSeed world 1 0) g)) = world.extractLsb' 5 59 := by
  rintro ⟨rs, cHigh, hN, hspec⟩
  obtain ⟨g₁, hg₁⟩ := hspec (colW1List.getD 0 0)
  obtain ⟨g₂, hg₂⟩ := hspec (colW2List.getD 0 0)
  have hgg : g₁ = g₂ := by
    apply Fin.ext
    have h1 := g₁.isLt
    have h2 := g₂.isLt
    omega
  subst hgg
  have heq : (colW1List.getD 0 0).extractLsb' 5 59 = (colW2List.getD 0 0).extractLsb' 5 59 := by
    exact hg₁.symm.trans hg₂
  have hne : (colW1List.getD 0 0).extractLsb' 5 59 ≠ (colW2List.getD 0 0).extractLsb' 5 59 := by
    decide
  exact hne heq

#print axioms no_lutCircuit64_computes_parity
#print axioms no_unit_guess_unranker

/-! ## Consequences for `High59Unranker` circuits -/

/-- Same definition as in `problem.lean` (repeated here so this file stays standalone). -/
def High59UnrankerLocal (chunkX chunkZ : u64) (budget : Nat) : Prop :=
  ∃ (rs : List Nat) (cHigh : LUTCircuit (64 + digitWidth rs) 59),
    0 < rs.prod ∧ rs.prod ≤ 2 ^ 58 ∧
    cHigh.program.cost affineLUTCost ≤ budget ∧
    ∀ world : u64, ∃ g : Fin rs.prod,
      bvOfFn (cHigh.eval affineLUTInterp
        (inputWires rs (decorationSeed world chunkX chunkZ) g)) =
        world.extractLsb' 5 59

/-- For ANY `High59Unranker 1 0 budget` (regardless of gate budget!) and EVERY nonzero
parity mask `m`, there exist an observation `o` and two guesses `g₁, g₂` whose output
parities on `m` disagree. In particular no `m`-parity of the circuit output is constant
across guesses or a deterministic function `b(o)` of the observation. -/
theorem high59Unranker_output_parity_must_vary (budget : Nat)
    (h : High59UnrankerLocal 1 0 budget) (m : BitVec 59) (hm : m ≠ 0) :
    ∃ (rs : List Nat) (cHigh : LUTCircuit (64 + digitWidth rs) 59),
      0 < rs.prod ∧ rs.prod ≤ 2 ^ 58 ∧ cHigh.program.cost affineLUTCost ≤ budget ∧
      (∃ o : u64, ∃ g₁ g₂ : Fin rs.prod,
        gf2InnerProduct m (bvOfFn (cHigh.eval affineLUTInterp (inputWires rs o g₁))) ≠
        gf2InnerProduct m (bvOfFn (cHigh.eval affineLUTInterp (inputWires rs o g₂)))) ∧
      ¬ (∃ b : u64 → Bool, ∀ o : u64, ∀ g : Fin rs.prod,
          gf2InnerProduct m (bvOfFn (cHigh.eval affineLUTInterp (inputWires rs o g))) = b o) := by
  obtain ⟨rs, cHigh, hpos, hN, hcost, hspec⟩ := h
  obtain ⟨w₁, w₂, hD, wne, hpar_ne⟩ := exists_colliding_pair_diff_parity m hm
  obtain ⟨g₁, hg₁⟩ := hspec w₁
  obtain ⟨g₂, hg₂⟩ := hspec w₂
  have hg₂' : bvOfFn (cHigh.eval affineLUTInterp
      (inputWires rs (decorationSeed w₁ 1 0) g₂)) = w₂.extractLsb' 5 59 := by
    rw [hD]; exact hg₂
  have hF1 : gf2InnerProduct m (bvOfFn (cHigh.eval affineLUTInterp
      (inputWires rs (decorationSeed w₁ 1 0) g₁))) =
      gf2InnerProduct m (w₁.extractLsb' 5 59) := by rw [hg₁]
  have hF2 : gf2InnerProduct m (bvOfFn (cHigh.eval affineLUTInterp
      (inputWires rs (decorationSeed w₁ 1 0) g₂))) =
      gf2InnerProduct m (w₂.extractLsb' 5 59) := by rw [hg₂']
  have hFne : gf2InnerProduct m (bvOfFn (cHigh.eval affineLUTInterp
      (inputWires rs (decorationSeed w₁ 1 0) g₁))) ≠
      gf2InnerProduct m (bvOfFn (cHigh.eval affineLUTInterp
      (inputWires rs (decorationSeed w₁ 1 0) g₂))) := by
    rw [hF1, hF2]; exact hpar_ne
  refine ⟨rs, cHigh, hpos, hN, hcost, ⟨decorationSeed w₁ 1 0, g₁, g₂, hFne⟩, ?_⟩
  rintro ⟨b, hb⟩
  apply hFne
  rw [hb (decorationSeed w₁ 1 0) g₁, hb (decorationSeed w₁ 1 0) g₂]

#print axioms high59Unranker_output_parity_must_vary

/-- Pure functional version (any unranking function `F`, not only circuits): for every
nonzero parity mask `m` of the target bits, `g ↦ gf2InnerProduct m (F o g)` must be
non-constant at some observation `o` — guess dependence cannot be parity-constant. -/
theorem unranker_function_parity_must_vary (N : Nat) (F : u64 → Fin N → BitVec 59)
    (hF : ∀ world : u64, ∃ g : Fin N,
      F (decorationSeed world 1 0) g = world.extractLsb' 5 59)
    (m : BitVec 59) (hm : m ≠ 0) :
    ∃ o : u64, ∃ g₁ g₂ : Fin N,
      gf2InnerProduct m (F o g₁) ≠ gf2InnerProduct m (F o g₂) := by
  obtain ⟨w₁, w₂, hD, wne, hpar_ne⟩ := exists_colliding_pair_diff_parity m hm
  obtain ⟨g₁, hg₁⟩ := hF w₁
  obtain ⟨g₂, hg₂⟩ := hF w₂
  refine ⟨decorationSeed w₁ 1 0, g₁, g₂, ?_⟩
  rw [hg₁]
  rw [← hD] at hg₂
  rw [hg₂] at *
  exact hpar_ne

#print axioms unranker_function_parity_must_vary
