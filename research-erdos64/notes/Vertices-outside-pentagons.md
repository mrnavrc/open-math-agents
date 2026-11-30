# A cubic graph with a vertex outside every pentagon

Here a pentagon is a simple cycle of length five. Both propositions below have written proofs. Neither proposition has been formalized in Lean. The pentagon-covered theorem in the accompanying work is a separate, machine-checked result.

## A unique pentagon with all other cycles arbitrarily long

**Proposition 1.** For every integer \(K\), there is a connected finite simple cubic graph with exactly one pentagon, up to its choice of starting vertex and orientation, in which every other simple cycle has length greater than \(K\).

Choose an integer \(g>\max\{K+1,6\}\). Erdős and Sachs proved the existence of finite regular graphs of any prescribed degree at least three and arbitrarily large girth. Take a connected component \(H\) of a cubic graph of girth at least \(g\). [P. Erdős and H. Sachs, *Reguläre Graphen gegebener Taillenweite mit minimaler Knotenzahl*, Wiss. Z. Martin-Luther-Univ. Halle-Wittenberg, Math.-Natur. Reihe 12 (1963), 251–258, §I](https://www.renyi.hu/~p_erdos/1963-16.pdf)

Take a three-vertex path \(T\) in \(H\). Its ends are nonadjacent, since \(H\) is triangle-free. Exactly five edges leave \(T\). Their five exterior endpoints are distinct, since a repeated exterior endpoint would close a cycle of length three or four through \(T\). Delete \(T\), insert a pentagon \(P\), and join its five vertices bijectively to the five exterior endpoints. The resulting graph is simple, cubic and connected. In particular, every component left by deletion of \(T\) attaches to \(P\).

Any path in \(H-T\) between two distinct attachment vertices has length at least \(g-4\). Indeed, the route between its ends through \(T\) uses the two attachment edges and at most two edges of \(T\), so the two paths form a simple cycle in \(H\). Consider a simple cycle of the new graph that meets both \(P\) and the exterior. It uses an exterior path between two distinct attachment vertices, two attachment edges, and at least one edge of \(P\), since each vertex of \(P\) has only one exterior neighbor. Its length is therefore at least \(g-1\). Cycles entirely in the exterior have length at least \(g\), and the only cycle contained in \(P\) is \(P\) itself. This proves the proposition.

In particular, no fixed finite list of dyadic cycle lengths suffices for cubic graphs of girth five with an uncovered vertex, even when the graph has exactly one pentagon. A dyadic cycle of length above \(K\) remains possible in every graph constructed here.

## The third distance layer of an uncovered vertex

**Proposition 2.** Let \(G\) be a connected finite simple cubic graph without cycles of lengths three, four or eight. Suppose \(x\) lies on no pentagon. Write \(S_i\) for the vertices at distance \(i\) from \(x\). Then \(|S_3|\geq8\), the graph induced by \(S_3\) is a disjoint union of paths on at most eight vertices, and \(S_4\) is nonempty. Consequently \(|V(G)|\geq20\).

The neighbors of \(x\) have two children each in \(S_2\). Triangle- and square-freeness make the six children distinct. The two children of each neighbor form one *branch*. Children in a single branch cannot be adjacent, because that gives a triangle. An edge between children in different branches gives a pentagon through \(x\). Thus \(S_2\) is independent, its six vertices each have one parent in \(S_1\), and twelve edges run from \(S_2\) to \(S_3\). For \(y\in S_3\), call its neighbors in \(S_2\) its parents. These parents occupy distinct branches, since two in one branch give a square.

We use two observations about parents of distinct vertices \(y,z\in S_3\).

1. Suppose \(y\) has parents \(a,b\) and \(z\) has parents \(a',b'\), with \(a,a'\) in one branch and \(b,b'\) in another. If \(a\ne a'\) and \(b\ne b'\), an octagon runs from \(a\) through \(y,b\), the common neighbor of \(b,b'\) in \(S_1\), then \(b',z,a'\) and the common neighbor of \(a',a\) in \(S_1\), back to \(a\).
2. Suppose \(y,z\) share a parent \(a\), and have respective further parents \(b,c\) in two different branches. Let \(B,C\in S_1\) be the neighbors of \(b,c\). Then \(x,B,b,y,a,z,c,C,x\) is an octagon.

If a vertex \(y\) has three parents, it is the only vertex with more than one parent. Indeed, any second such vertex \(z\) cannot share two parents with \(y\), since this makes a square. If they share one parent, observation 2 applies after choosing the appropriate further parent of \(y\). If they share none, observation 1 applies to the two branches of any pair of parents of \(z\). The twelve edges then give one vertex with three parents and nine with one, so \(|S_3|=10\).

Otherwise each vertex with two parents defines an edge on the six vertices of \(S_2\). No pair is used twice, by square-freeness. For a fixed pair of branches, observation 1 says that every two such edges meet. A pair of branches has just two vertices on each side, so its edges form a star with at most two edges. Observation 2 makes the nonempty stars for different pairs of branches vertex-disjoint. A star with \(m=1\) or \(2\) edges uses \(m+1\geq3m/2\) vertices. The six available vertices therefore support at most four edges in total. If there are \(d\) vertices with two parents, \(|S_3|=12-d\geq8\) and \(12-2d\geq4\) third-layer vertices have exactly one parent.

Now take a two-edge path \(y_0,y_1,y_2\) inside \(S_3\). If parents of \(y_0,y_2\) lie in different branches, the six-edge tree path between \(y_0,y_2\) through those parents and \(x\) closes an octagon. Thus every choice of parents gives the same branch at both ends. Each endpoint has a unique parent, and the two parents are different, since a shared one closes a square. Consequently the parent at position \(i+2\) along a third-layer path is the other child of the same branch as the parent at \(i\). A path on nine vertices would give \(y_0,y_4,y_8\) the same parent. A vertex of \(S_2\) has only two neighbors in \(S_3\), so such a path is impossible.

The induced graph on \(S_3\) has maximum degree at most two. If it contained a cycle, that cycle would have at most eight vertices. On a cycle the sequence of parents repeats after four positions and changes after two, so its least period is four and the cycle length is divisible by four. Both possible lengths, four and eight, are forbidden. This proves the path assertion.

If \(S_4\) were empty, every third-layer vertex with exactly one parent would have its other two neighbors in \(S_3\). These two neighbors themselves have exactly one parent by the two-edge path observation. The vertices with exactly one parent would therefore induce a nonempty finite 2-regular graph, which contains a cycle. This contradicts the preceding paragraph. Counting \(1+3+6+8+1\) vertices in the first five layers gives at least 19 vertices. The order of a cubic graph is even, giving the claimed lower bound of 20.
