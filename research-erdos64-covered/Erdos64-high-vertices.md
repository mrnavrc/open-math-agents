# Cubic vertices in a minimal Erdős–Gyárfás counterexample

Suppose a finite simple graph of minimum degree at least three has no cycle of length a power of two. Choose such a graph $G$ with as few vertices as possible, then as few edges as possible. Write $n=|V(G)|$, $m=|E(G)|$, $c=|\{v:d(v)=3\}|$, and $h=|\{v:d(v)\ge4\}|$. Let $c_i$ count cubic vertices with exactly $i$ neighbors of degree at least four, and put $s=\sum_{d(v)\ge4}(d(v)-4)$.

**Bounds.** Always $m\le 2n-4$, equivalently $c\ge 8+s$. If $h\ge6$, then

$$c\ge 2h+5+c_0+s,\qquad c_1\ge10+s.$$

**Proof.** A square-free, 2-degenerate graph on $t\ge6$ vertices has at most $2t-5$ edges. Here square-free means having no cycle of length four, including cycles with chords. Delete vertices of degree at most two until six remain. A six-vertex square-free graph has at most seven edges. To see this, choose a vertex $v$ of degree $d\ge3$, if one exists, and put $r=5-d$. The simple two-edge paths starting at $v$ have distinct endpoints, so the sum of degrees over its neighbors is at most $d+5$. Each of the $r$ remaining vertices has at most one neighbor in $N(v)$, hence degree at most $r$. Thus twice the edge count is at most $2d+5+r^2\le15$. If every degree is at most two the edge bound follows at once. The threshold six matters for this lemma. Two triangles sharing a single vertex have five vertices and six edges.

Every edge of $G$ has a cubic endpoint, since we could otherwise delete it. Every vertex has a cubic neighbor, since we could otherwise delete the vertex. Any vertex starts at least six simple two-edge paths, with distinct endpoints other than itself, so $n\ge7$. Deleting one cubic vertex leaves a square-free, 2-degenerate graph by order minimality. The bound just proved gives $m-3\le2(n-1)-5$. The degree sum $2m=4n-c+s$ yields $c\ge8+s$.

For the remaining bounds use the Ducoffe–Dumitru graph $J$ on the $h$ high vertices. Each cubic vertex with two high neighbors gives one edge between those neighbors. A repeated pair would give a four-cycle in $G$. A simple cycle of $J$ lifts to a simple cycle of twice its length in $G$, so $J$ is square-free and has no dyadic cycle. Its order is smaller than $n$, hence $J$ is 2-degenerate by minimality. If $h\ge6$ this gives $c_2=|E(J)|\le2h-5$. Each cubic vertex has a cubic neighbor, so $c=c_0+c_1+c_2$. Count edges incident to high vertices to obtain $4h+s=c_1+2c_2$. Substitution gives both bounds.

**Literature comparison.** Ducoffe and Dumitru establish the high-vertex projection and the doubling and degeneracy properties in Lemma 3.5. Their Theorem 3.3 gives $m\le2n-2$ and Theorem 3.7 gives $c\ge2h+3$. The present argument uses the order-six square-free edge bound in both of their peeling arguments. These conclusions constrain a hypothetical counterexample and leave the conjecture open. [Ducoffe and Dumitru, §§3.1–3.2](https://arxiv.org/html/2609.28594v1#S3.SS2)
